import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_faa : scan (.fork initial deck) 15 f_faa 3 5 500 = true := by decide +kernel
theorem part_faba : scan (.fork initial deck) 14 f_faba 4 105 5010 = true := by decide +kernel
theorem part_fabb : scan (.fork initial deck) 14 f_fabb 4 1105 5011 = true := by decide +kernel
theorem part_fabc : scan (.fork initial deck) 14 f_fabc 4 2105 5012 = true := by decide +kernel
theorem part_fabe : scan (.fork initial deck) 14 f_fabe 4 4105 5014 = true := by decide +kernel
theorem part_fabi : scan (.fork initial deck) 14 f_fabi 4 8105 5018 = true := by decide +kernel
theorem part_fab : scan (.fork initial deck) 15 f_fab 3 105 501 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_faba
  · apply takeCell
    · decide +kernel
    · exact part_fabb
  · apply takeCell
    · decide +kernel
    · exact part_fabc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fabe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fabi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fac : scan (.fork initial deck) 15 f_fac 3 205 502 = true := by decide +kernel
theorem part_fad : scan (.fork initial deck) 15 f_fad 3 305 503 = true := by decide +kernel
theorem part_fafa : scan (.fork initial deck) 14 f_fafa 4 505 5050 = true := by decide +kernel
theorem part_fafb : scan (.fork initial deck) 14 f_fafb 4 1505 5051 = true := by decide +kernel
theorem part_faff : scan (.fork initial deck) 14 f_faff 4 5505 5055 = true := by decide +kernel
theorem part_fafi : scan (.fork initial deck) 14 f_fafi 4 8505 5058 = true := by decide +kernel
theorem part_fafj : scan (.fork initial deck) 14 f_fafj 4 9505 5059 = true := by decide +kernel
theorem part_faf : scan (.fork initial deck) 15 f_faf 3 505 505 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fafa
  · apply takeCell
    · decide +kernel
    · exact part_fafb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_faff
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fafi
  · apply takeCell
    · decide +kernel
    · exact part_fafj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fag : scan (.fork initial deck) 15 f_fag 3 605 506 = true := by decide +kernel
theorem part_fah : scan (.fork initial deck) 15 f_fah 3 705 507 = true := by decide +kernel
theorem part_fai : scan (.fork initial deck) 15 f_fai 3 805 508 = true := by decide +kernel
theorem part_fap : scan (.fork initial deck) 15 f_fap 3 1505 515 = true := by decide +kernel
theorem part_faq : scan (.fork initial deck) 15 f_faq 3 1605 516 = true := by decide +kernel
theorem part_far : scan (.fork initial deck) 15 f_far 3 1705 517 = true := by decide +kernel
theorem part_fas : scan (.fork initial deck) 15 f_fas 3 1805 518 = true := by decide +kernel
theorem part_fa : scan (.fork initial deck) 16 f_fa 2 5 50 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_faa
  · apply takeCell
    · decide +kernel
    · exact part_fab
  · apply takeCell
    · decide +kernel
    · exact part_fac
  · apply takeCell
    · decide +kernel
    · exact part_fad
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_faf
  · apply takeCell
    · decide +kernel
    · exact part_fag
  · apply takeCell
    · decide +kernel
    · exact part_fah
  · apply takeCell
    · decide +kernel
    · exact part_fai
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fap
  · apply takeCell
    · decide +kernel
    · exact part_faq
  · apply takeCell
    · decide +kernel
    · exact part_far
  · apply takeCell
    · decide +kernel
    · exact part_fas

theorem part_fba : scan (.fork initial deck) 15 f_fba 3 15 510 = true := by decide +kernel
theorem part_fbbb : scan (.fork initial deck) 14 f_fbbb 4 1115 5111 = true := by decide +kernel
theorem part_fbbc : scan (.fork initial deck) 14 f_fbbc 4 2115 5112 = true := by decide +kernel
theorem part_fbbd : scan (.fork initial deck) 14 f_fbbd 4 3115 5113 = true := by decide +kernel
theorem part_fbbf : scan (.fork initial deck) 14 f_fbbf 4 5115 5115 = true := by decide +kernel
theorem part_fbbg : scan (.fork initial deck) 14 f_fbbg 4 6115 5116 = true := by decide +kernel
theorem part_fbbj : scan (.fork initial deck) 14 f_fbbj 4 9115 5119 = true := by decide +kernel
theorem part_fbbk : scan (.fork initial deck) 14 f_fbbk 4 10115 5120 = true := by decide +kernel
theorem part_fbbn : scan (.fork initial deck) 14 f_fbbn 4 13115 5123 = true := by decide +kernel
theorem part_fbbr : scan (.fork initial deck) 14 f_fbbr 4 17115 5127 = true := by decide +kernel
theorem part_fbbs : scan (.fork initial deck) 14 f_fbbs 4 18115 5128 = true := by decide +kernel
theorem part_fbb : scan (.fork initial deck) 15 f_fbb 3 115 511 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbbb
  · apply takeCell
    · decide +kernel
    · exact part_fbbc
  · apply takeCell
    · decide +kernel
    · exact part_fbbd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbbf
  · apply takeCell
    · decide +kernel
    · exact part_fbbg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbbj
  · apply takeCell
    · decide +kernel
    · exact part_fbbk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbbn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbbr
  · apply takeCell
    · decide +kernel
    · exact part_fbbs

theorem part_fbcb : scan (.fork initial deck) 14 f_fbcb 4 1215 5121 = true := by decide +kernel
theorem part_fbcc : scan (.fork initial deck) 14 f_fbcc 4 2215 5122 = true := by decide +kernel
theorem part_fbcg : scan (.fork initial deck) 14 f_fbcg 4 6215 5126 = true := by decide +kernel
theorem part_fbch : scan (.fork initial deck) 14 f_fbch 4 7215 5127 = true := by decide +kernel
theorem part_fbck : scan (.fork initial deck) 14 f_fbck 4 10215 5130 = true := by decide +kernel
theorem part_fbcl : scan (.fork initial deck) 14 f_fbcl 4 11215 5131 = true := by decide +kernel
theorem part_fbco : scan (.fork initial deck) 14 f_fbco 4 14215 5134 = true := by decide +kernel
theorem part_fbcp : scan (.fork initial deck) 14 f_fbcp 4 15215 5135 = true := by decide +kernel
theorem part_fbcq : scan (.fork initial deck) 14 f_fbcq 4 16215 5136 = true := by decide +kernel
theorem part_fbc : scan (.fork initial deck) 15 f_fbc 3 215 512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbcb
  · apply takeCell
    · decide +kernel
    · exact part_fbcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbcg
  · apply takeCell
    · decide +kernel
    · exact part_fbch
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbck
  · apply takeCell
    · decide +kernel
    · exact part_fbcl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbco
  · apply takeCell
    · decide +kernel
    · exact part_fbcp
  · apply takeCell
    · decide +kernel
    · exact part_fbcq
  · decide +kernel
  · decide +kernel

theorem part_fbd : scan (.fork initial deck) 15 f_fbd 3 315 513 = true := by decide +kernel
theorem part_fbe : scan (.fork initial deck) 15 f_fbe 3 415 514 = true := by decide +kernel
theorem part_fbfa : scan (.fork initial deck) 14 f_fbfa 4 515 5150 = true := by decide +kernel
theorem part_fbfb : scan (.fork initial deck) 14 f_fbfb 4 1515 5151 = true := by decide +kernel
theorem part_fbfc : scan (.fork initial deck) 14 f_fbfc 4 2515 5152 = true := by decide +kernel
theorem part_fbff : scan (.fork initial deck) 14 f_fbff 4 5515 5155 = true := by decide +kernel
theorem part_fbfg : scan (.fork initial deck) 14 f_fbfg 4 6515 5156 = true := by decide +kernel
theorem part_fbfi : scan (.fork initial deck) 14 f_fbfi 4 8515 5158 = true := by decide +kernel
theorem part_fbfj : scan (.fork initial deck) 14 f_fbfj 4 9515 5159 = true := by decide +kernel
theorem part_fbfr : scan (.fork initial deck) 14 f_fbfr 4 17515 5167 = true := by decide +kernel
theorem part_fbfs : scan (.fork initial deck) 14 f_fbfs 4 18515 5168 = true := by decide +kernel
theorem part_fbf : scan (.fork initial deck) 15 f_fbf 3 515 515 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fbfa
  · apply takeCell
    · decide +kernel
    · exact part_fbfb
  · apply takeCell
    · decide +kernel
    · exact part_fbfc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbff
  · apply takeCell
    · decide +kernel
    · exact part_fbfg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbfi
  · apply takeCell
    · decide +kernel
    · exact part_fbfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbfr
  · apply takeCell
    · decide +kernel
    · exact part_fbfs

theorem part_fbga : scan (.fork initial deck) 14 f_fbga 4 615 5160 = true := by decide +kernel
theorem part_fbgb : scan (.fork initial deck) 14 f_fbgb 4 1615 5161 = true := by decide +kernel
theorem part_fbgca : scan (.fork initial deck) 13 f_fbgca 5 2615 51620 = true := by decide +kernel
theorem part_fbgcb : scan (.fork initial deck) 13 f_fbgcb 5 12615 51621 = true := by decide +kernel
theorem part_fbgcc : scan (.fork initial deck) 13 f_fbgcc 5 22615 51622 = true := by decide +kernel
theorem part_fbgcf : scan (.fork initial deck) 13 f_fbgcf 5 52615 51625 = true := by decide +kernel
theorem part_fbgcg : scan (.fork initial deck) 13 f_fbgcg 5 62615 51626 = true := by decide +kernel
theorem part_fbgc : scan (.fork initial deck) 14 f_fbgc 4 2615 5162 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fbgca
  · apply takeCell
    · decide +kernel
    · exact part_fbgcb
  · apply takeCell
    · decide +kernel
    · exact part_fbgcc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbgcf
  · apply takeCell
    · decide +kernel
    · exact part_fbgcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fbgd : scan (.fork initial deck) 14 f_fbgd 4 3615 5163 = true := by decide +kernel
theorem part_fbge : scan (.fork initial deck) 14 f_fbge 4 4615 5164 = true := by decide +kernel
theorem part_fbgf : scan (.fork initial deck) 14 f_fbgf 4 5615 5165 = true := by decide +kernel
theorem part_fbgg : scan (.fork initial deck) 14 f_fbgg 4 6615 5166 = true := by decide +kernel
theorem part_fbgh : scan (.fork initial deck) 14 f_fbgh 4 7615 5167 = true := by decide +kernel
theorem part_fbgi : scan (.fork initial deck) 14 f_fbgi 4 8615 5168 = true := by decide +kernel
theorem part_fbgk : scan (.fork initial deck) 14 f_fbgk 4 10615 5170 = true := by decide +kernel
theorem part_fbgo : scan (.fork initial deck) 14 f_fbgo 4 14615 5174 = true := by decide +kernel
theorem part_fbgs : scan (.fork initial deck) 14 f_fbgs 4 18615 5178 = true := by decide +kernel
theorem part_fbg : scan (.fork initial deck) 15 f_fbg 3 615 516 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fbga
  · apply takeCell
    · decide +kernel
    · exact part_fbgb
  · apply takeCell
    · decide +kernel
    · exact part_fbgc
  · apply takeCell
    · decide +kernel
    · exact part_fbgd
  · apply takeCell
    · decide +kernel
    · exact part_fbge
  · apply takeCell
    · decide +kernel
    · exact part_fbgf
  · apply takeCell
    · decide +kernel
    · exact part_fbgg
  · apply takeCell
    · decide +kernel
    · exact part_fbgh
  · apply takeCell
    · decide +kernel
    · exact part_fbgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbgs

theorem part_fbhb : scan (.fork initial deck) 14 f_fbhb 4 1715 5171 = true := by decide +kernel
theorem part_fbhe : scan (.fork initial deck) 14 f_fbhe 4 4715 5174 = true := by decide +kernel
theorem part_fbhg : scan (.fork initial deck) 14 f_fbhg 4 6715 5176 = true := by decide +kernel
theorem part_fbhh : scan (.fork initial deck) 14 f_fbhh 4 7715 5177 = true := by decide +kernel
theorem part_fbhj : scan (.fork initial deck) 14 f_fbhj 4 9715 5179 = true := by decide +kernel
theorem part_fbhl : scan (.fork initial deck) 14 f_fbhl 4 11715 5181 = true := by decide +kernel
theorem part_fbhp : scan (.fork initial deck) 14 f_fbhp 4 15715 5185 = true := by decide +kernel
theorem part_fbhq : scan (.fork initial deck) 14 f_fbhq 4 16715 5186 = true := by decide +kernel
theorem part_fbh : scan (.fork initial deck) 15 f_fbh 3 715 517 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbhb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbhe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbhg
  · apply takeCell
    · decide +kernel
    · exact part_fbhh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbhp
  · apply takeCell
    · decide +kernel
    · exact part_fbhq
  · decide +kernel
  · decide +kernel

theorem part_fbia : scan (.fork initial deck) 14 f_fbia 4 815 5180 = true := by decide +kernel
theorem part_fbid : scan (.fork initial deck) 14 f_fbid 4 3815 5183 = true := by decide +kernel
theorem part_fbif : scan (.fork initial deck) 14 f_fbif 4 5815 5185 = true := by decide +kernel
theorem part_fbii : scan (.fork initial deck) 14 f_fbii 4 8815 5188 = true := by decide +kernel
theorem part_fbi : scan (.fork initial deck) 15 f_fbi 3 815 518 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fbia
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbid
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbif
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fbj : scan (.fork initial deck) 15 f_fbj 3 915 519 = true := by decide +kernel
theorem part_fbka : scan (.fork initial deck) 14 f_fbka 4 1015 5200 = true := by decide +kernel
theorem part_fbkb : scan (.fork initial deck) 14 f_fbkb 4 2015 5201 = true := by decide +kernel
theorem part_fbkc : scan (.fork initial deck) 14 f_fbkc 4 3015 5202 = true := by decide +kernel
theorem part_fbke : scan (.fork initial deck) 14 f_fbke 4 5015 5204 = true := by decide +kernel
theorem part_fbkf : scan (.fork initial deck) 14 f_fbkf 4 6015 5205 = true := by decide +kernel
theorem part_fbkg : scan (.fork initial deck) 14 f_fbkg 4 7015 5206 = true := by decide +kernel
theorem part_fbkk : scan (.fork initial deck) 14 f_fbkk 4 11015 5210 = true := by decide +kernel
theorem part_fbko : scan (.fork initial deck) 14 f_fbko 4 15015 5214 = true := by decide +kernel
theorem part_fbks : scan (.fork initial deck) 14 f_fbks 4 19015 5218 = true := by decide +kernel
theorem part_fbk : scan (.fork initial deck) 15 f_fbk 3 1015 520 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fbka
  · apply takeCell
    · decide +kernel
    · exact part_fbkb
  · apply takeCell
    · decide +kernel
    · exact part_fbkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbke
  · apply takeCell
    · decide +kernel
    · exact part_fbkf
  · apply takeCell
    · decide +kernel
    · exact part_fbkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbks

theorem part_fbl : scan (.fork initial deck) 15 f_fbl 3 1115 521 = true := by decide +kernel
theorem part_fbm : scan (.fork initial deck) 15 f_fbm 3 1215 522 = true := by decide +kernel
theorem part_fbn : scan (.fork initial deck) 15 f_fbn 3 1315 523 = true := by decide +kernel
theorem part_fbof : scan (.fork initial deck) 14 f_fbof 4 6415 5245 = true := by decide +kernel
theorem part_fbok : scan (.fork initial deck) 14 f_fbok 4 11415 5250 = true := by decide +kernel
theorem part_fboo : scan (.fork initial deck) 14 f_fboo 4 15415 5254 = true := by decide +kernel
theorem part_fbop : scan (.fork initial deck) 14 f_fbop 4 16415 5255 = true := by decide +kernel
theorem part_fbo : scan (.fork initial deck) 15 f_fbo 3 1415 524 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbof
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbok
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fboo
  · apply takeCell
    · decide +kernel
    · exact part_fbop
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fbpc : scan (.fork initial deck) 14 f_fbpc 4 3515 5252 = true := by decide +kernel
theorem part_fbpj : scan (.fork initial deck) 14 f_fbpj 4 10515 5259 = true := by decide +kernel
theorem part_fbpm : scan (.fork initial deck) 14 f_fbpm 4 13515 5262 = true := by decide +kernel
theorem part_fbpp : scan (.fork initial deck) 14 f_fbpp 4 16515 5265 = true := by decide +kernel
theorem part_fbpq : scan (.fork initial deck) 14 f_fbpq 4 17515 5266 = true := by decide +kernel
theorem part_fbp : scan (.fork initial deck) 15 f_fbp 3 1515 525 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbpc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbpj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbpm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbpp
  · apply takeCell
    · decide +kernel
    · exact part_fbpq
  · decide +kernel
  · decide +kernel

theorem part_fbq : scan (.fork initial deck) 15 f_fbq 3 1615 526 = true := by decide +kernel
theorem part_fbr : scan (.fork initial deck) 15 f_fbr 3 1715 527 = true := by decide +kernel
theorem part_fbsb : scan (.fork initial deck) 14 f_fbsb 4 2815 5281 = true := by decide +kernel
theorem part_fbsc : scan (.fork initial deck) 14 f_fbsc 4 3815 5282 = true := by decide +kernel
theorem part_fbse : scan (.fork initial deck) 14 f_fbse 4 5815 5284 = true := by decide +kernel
theorem part_fbsf : scan (.fork initial deck) 14 f_fbsf 4 6815 5285 = true := by decide +kernel
theorem part_fbso : scan (.fork initial deck) 14 f_fbso 4 15815 5294 = true := by decide +kernel
theorem part_fbsp : scan (.fork initial deck) 14 f_fbsp 4 16815 5295 = true := by decide +kernel
theorem part_fbs : scan (.fork initial deck) 15 f_fbs 3 1815 528 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbsb
  · apply takeCell
    · decide +kernel
    · exact part_fbsc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fbse
  · apply takeCell
    · decide +kernel
    · exact part_fbsf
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
    · exact part_fbso
  · apply takeCell
    · decide +kernel
    · exact part_fbsp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fb : scan (.fork initial deck) 16 f_fb 2 15 51 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fba
  · apply takeCell
    · decide +kernel
    · exact part_fbb
  · apply takeCell
    · decide +kernel
    · exact part_fbc
  · apply takeCell
    · decide +kernel
    · exact part_fbd
  · apply takeCell
    · decide +kernel
    · exact part_fbe
  · apply takeCell
    · decide +kernel
    · exact part_fbf
  · apply takeCell
    · decide +kernel
    · exact part_fbg
  · apply takeCell
    · decide +kernel
    · exact part_fbh
  · apply takeCell
    · decide +kernel
    · exact part_fbi
  · apply takeCell
    · decide +kernel
    · exact part_fbj
  · apply takeCell
    · decide +kernel
    · exact part_fbk
  · apply takeCell
    · decide +kernel
    · exact part_fbl
  · apply takeCell
    · decide +kernel
    · exact part_fbm
  · apply takeCell
    · decide +kernel
    · exact part_fbn
  · apply takeCell
    · decide +kernel
    · exact part_fbo
  · apply takeCell
    · decide +kernel
    · exact part_fbp
  · apply takeCell
    · decide +kernel
    · exact part_fbq
  · apply takeCell
    · decide +kernel
    · exact part_fbr
  · apply takeCell
    · decide +kernel
    · exact part_fbs

theorem part_fca : scan (.fork initial deck) 15 f_fca 3 25 520 = true := by decide +kernel
theorem part_fcb : scan (.fork initial deck) 15 f_fcb 3 125 521 = true := by decide +kernel
theorem part_fccb : scan (.fork initial deck) 14 f_fccb 4 1225 5221 = true := by decide +kernel
theorem part_fccg : scan (.fork initial deck) 14 f_fccg 4 6225 5226 = true := by decide +kernel
theorem part_fcch : scan (.fork initial deck) 14 f_fcch 4 7225 5227 = true := by decide +kernel
theorem part_fccj : scan (.fork initial deck) 14 f_fccj 4 9225 5229 = true := by decide +kernel
theorem part_fccm : scan (.fork initial deck) 14 f_fccm 4 12225 5232 = true := by decide +kernel
theorem part_fcco : scan (.fork initial deck) 14 f_fcco 4 14225 5234 = true := by decide +kernel
theorem part_fcc : scan (.fork initial deck) 15 f_fcc 3 225 522 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fccb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fccg
  · apply takeCell
    · decide +kernel
    · exact part_fcch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fccj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fccm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fcda : scan (.fork initial deck) 14 f_fcda 4 325 5230 = true := by decide +kernel
theorem part_fcdd : scan (.fork initial deck) 14 f_fcdd 4 3325 5233 = true := by decide +kernel
theorem part_fcde : scan (.fork initial deck) 14 f_fcde 4 4325 5234 = true := by decide +kernel
theorem part_fcdf : scan (.fork initial deck) 14 f_fcdf 4 5325 5235 = true := by decide +kernel
theorem part_fcdg : scan (.fork initial deck) 14 f_fcdg 4 6325 5236 = true := by decide +kernel
theorem part_fcdh : scan (.fork initial deck) 14 f_fcdh 4 7325 5237 = true := by decide +kernel
theorem part_fcdi : scan (.fork initial deck) 14 f_fcdi 4 8325 5238 = true := by decide +kernel
theorem part_fcdj : scan (.fork initial deck) 14 f_fcdj 4 9325 5239 = true := by decide +kernel
theorem part_fcdl : scan (.fork initial deck) 14 f_fcdl 4 11325 5241 = true := by decide +kernel
theorem part_fcdm : scan (.fork initial deck) 14 f_fcdm 4 12325 5242 = true := by decide +kernel
theorem part_fcdp : scan (.fork initial deck) 14 f_fcdp 4 15325 5245 = true := by decide +kernel
theorem part_fcdq : scan (.fork initial deck) 14 f_fcdq 4 16325 5246 = true := by decide +kernel
theorem part_fcd : scan (.fork initial deck) 15 f_fcd 3 325 523 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fcda
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcdd
  · apply takeCell
    · decide +kernel
    · exact part_fcde
  · apply takeCell
    · decide +kernel
    · exact part_fcdf
  · apply takeCell
    · decide +kernel
    · exact part_fcdg
  · apply takeCell
    · decide +kernel
    · exact part_fcdh
  · apply takeCell
    · decide +kernel
    · exact part_fcdi
  · apply takeCell
    · decide +kernel
    · exact part_fcdj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcdl
  · apply takeCell
    · decide +kernel
    · exact part_fcdm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcdp
  · apply takeCell
    · decide +kernel
    · exact part_fcdq
  · decide +kernel
  · decide +kernel

theorem part_fcea : scan (.fork initial deck) 14 f_fcea 4 425 5240 = true := by decide +kernel
theorem part_fceb : scan (.fork initial deck) 14 f_fceb 4 1425 5241 = true := by decide +kernel
theorem part_fcee : scan (.fork initial deck) 14 f_fcee 4 4425 5244 = true := by decide +kernel
theorem part_fcef : scan (.fork initial deck) 14 f_fcef 4 5425 5245 = true := by decide +kernel
theorem part_fceg : scan (.fork initial deck) 14 f_fceg 4 6425 5246 = true := by decide +kernel
theorem part_fceh : scan (.fork initial deck) 14 f_fceh 4 7425 5247 = true := by decide +kernel
theorem part_fce : scan (.fork initial deck) 15 f_fce 3 425 524 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fcea
  · apply takeCell
    · decide +kernel
    · exact part_fceb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcee
  · apply takeCell
    · decide +kernel
    · exact part_fcef
  · apply takeCell
    · decide +kernel
    · exact part_fceg
  · apply takeCell
    · decide +kernel
    · exact part_fceh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fcf : scan (.fork initial deck) 15 f_fcf 3 525 525 = true := by decide +kernel
theorem part_fcgh : scan (.fork initial deck) 14 f_fcgh 4 7625 5267 = true := by decide +kernel
theorem part_fcgj : scan (.fork initial deck) 14 f_fcgj 4 9625 5269 = true := by decide +kernel
theorem part_fcgk : scan (.fork initial deck) 14 f_fcgk 4 10625 5270 = true := by decide +kernel
theorem part_fcgl : scan (.fork initial deck) 14 f_fcgl 4 11625 5271 = true := by decide +kernel
theorem part_fcgo : scan (.fork initial deck) 14 f_fcgo 4 14625 5274 = true := by decide +kernel
theorem part_fcgp : scan (.fork initial deck) 14 f_fcgp 4 15625 5275 = true := by decide +kernel
theorem part_fcg : scan (.fork initial deck) 15 f_fcg 3 625 526 = true := by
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
    · exact part_fcgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcgj
  · apply takeCell
    · decide +kernel
    · exact part_fcgk
  · apply takeCell
    · decide +kernel
    · exact part_fcgl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcgo
  · apply takeCell
    · decide +kernel
    · exact part_fcgp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fcha : scan (.fork initial deck) 14 f_fcha 4 725 5270 = true := by decide +kernel
theorem part_fchc : scan (.fork initial deck) 14 f_fchc 4 2725 5272 = true := by decide +kernel
theorem part_fchd : scan (.fork initial deck) 14 f_fchd 4 3725 5273 = true := by decide +kernel
theorem part_fche : scan (.fork initial deck) 14 f_fche 4 4725 5274 = true := by decide +kernel
theorem part_fchh : scan (.fork initial deck) 14 f_fchh 4 7725 5277 = true := by decide +kernel
theorem part_fchi : scan (.fork initial deck) 14 f_fchi 4 8725 5278 = true := by decide +kernel
theorem part_fchj : scan (.fork initial deck) 14 f_fchj 4 9725 5279 = true := by decide +kernel
theorem part_fchl : scan (.fork initial deck) 14 f_fchl 4 11725 5281 = true := by decide +kernel
theorem part_fchmh : scan (.fork initial deck) 13 f_fchmh 5 82725 52827 = true := by decide +kernel
theorem part_fchmi : scan (.fork initial deck) 13 f_fchmi 5 92725 52828 = true := by decide +kernel
theorem part_fchml : scan (.fork initial deck) 13 f_fchml 5 122725 52831 = true := by decide +kernel
theorem part_fchmm : scan (.fork initial deck) 13 f_fchmm 5 132725 52832 = true := by decide +kernel
theorem part_fchm : scan (.fork initial deck) 14 f_fchm 4 12725 5282 = true := by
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
    · exact part_fchmh
  · apply takeCell
    · decide +kernel
    · exact part_fchmi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fchml
  · apply takeCell
    · decide +kernel
    · exact part_fchmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fchp : scan (.fork initial deck) 14 f_fchp 4 15725 5285 = true := by decide +kernel
theorem part_fchq : scan (.fork initial deck) 14 f_fchq 4 16725 5286 = true := by decide +kernel
theorem part_fch : scan (.fork initial deck) 15 f_fch 3 725 527 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fcha
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fchc
  · apply takeCell
    · decide +kernel
    · exact part_fchd
  · apply takeCell
    · decide +kernel
    · exact part_fche
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fchh
  · apply takeCell
    · decide +kernel
    · exact part_fchi
  · apply takeCell
    · decide +kernel
    · exact part_fchj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fchl
  · apply takeCell
    · decide +kernel
    · exact part_fchm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fchp
  · apply takeCell
    · decide +kernel
    · exact part_fchq
  · decide +kernel
  · decide +kernel

theorem part_fcib : scan (.fork initial deck) 14 f_fcib 4 1825 5281 = true := by decide +kernel
theorem part_fcid : scan (.fork initial deck) 14 f_fcid 4 3825 5283 = true := by decide +kernel
theorem part_fcie : scan (.fork initial deck) 14 f_fcie 4 4825 5284 = true := by decide +kernel
theorem part_fcif : scan (.fork initial deck) 14 f_fcif 4 5825 5285 = true := by decide +kernel
theorem part_fcii : scan (.fork initial deck) 14 f_fcii 4 8825 5288 = true := by decide +kernel
theorem part_fcij : scan (.fork initial deck) 14 f_fcij 4 9825 5289 = true := by decide +kernel
theorem part_fcik : scan (.fork initial deck) 14 f_fcik 4 10825 5290 = true := by decide +kernel
theorem part_fcil : scan (.fork initial deck) 14 f_fcil 4 11825 5291 = true := by decide +kernel
theorem part_fci : scan (.fork initial deck) 15 f_fci 3 825 528 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcib
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcid
  · apply takeCell
    · decide +kernel
    · exact part_fcie
  · apply takeCell
    · decide +kernel
    · exact part_fcif
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcii
  · apply takeCell
    · decide +kernel
    · exact part_fcij
  · apply takeCell
    · decide +kernel
    · exact part_fcik
  · apply takeCell
    · decide +kernel
    · exact part_fcil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fcjc : scan (.fork initial deck) 14 f_fcjc 4 2925 5292 = true := by decide +kernel
theorem part_fcjd : scan (.fork initial deck) 14 f_fcjd 4 3925 5293 = true := by decide +kernel
theorem part_fcje : scan (.fork initial deck) 14 f_fcje 4 4925 5294 = true := by decide +kernel
theorem part_fcjg : scan (.fork initial deck) 14 f_fcjg 4 6925 5296 = true := by decide +kernel
theorem part_fcjh : scan (.fork initial deck) 14 f_fcjh 4 7925 5297 = true := by decide +kernel
theorem part_fcji : scan (.fork initial deck) 14 f_fcji 4 8925 5298 = true := by decide +kernel
theorem part_fcjj : scan (.fork initial deck) 14 f_fcjj 4 9925 5299 = true := by decide +kernel
theorem part_fcjm : scan (.fork initial deck) 14 f_fcjm 4 12925 5302 = true := by decide +kernel
theorem part_fcjp : scan (.fork initial deck) 14 f_fcjp 4 15925 5305 = true := by decide +kernel
theorem part_fcjs : scan (.fork initial deck) 14 f_fcjs 4 18925 5308 = true := by decide +kernel
theorem part_fcj : scan (.fork initial deck) 15 f_fcj 3 925 529 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcjc
  · apply takeCell
    · decide +kernel
    · exact part_fcjd
  · apply takeCell
    · decide +kernel
    · exact part_fcje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcjg
  · apply takeCell
    · decide +kernel
    · exact part_fcjh
  · apply takeCell
    · decide +kernel
    · exact part_fcji
  · apply takeCell
    · decide +kernel
    · exact part_fcjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcjm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcjp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcjs

theorem part_fckj : scan (.fork initial deck) 14 f_fckj 4 10025 5309 = true := by decide +kernel
theorem part_fckn : scan (.fork initial deck) 14 f_fckn 4 14025 5313 = true := by decide +kernel
theorem part_fcko : scan (.fork initial deck) 14 f_fcko 4 15025 5314 = true := by decide +kernel
theorem part_fckq : scan (.fork initial deck) 14 f_fckq 4 17025 5316 = true := by decide +kernel
theorem part_fck : scan (.fork initial deck) 15 f_fck 3 1025 530 = true := by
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
    · exact part_fckj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fckn
  · apply takeCell
    · decide +kernel
    · exact part_fcko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fckq
  · decide +kernel
  · decide +kernel

theorem part_fclc : scan (.fork initial deck) 14 f_fclc 4 3125 5312 = true := by decide +kernel
theorem part_fcld : scan (.fork initial deck) 14 f_fcld 4 4125 5313 = true := by decide +kernel
theorem part_fcle : scan (.fork initial deck) 14 f_fcle 4 5125 5314 = true := by decide +kernel
theorem part_fclg : scan (.fork initial deck) 14 f_fclg 4 7125 5316 = true := by decide +kernel
theorem part_fclh : scan (.fork initial deck) 14 f_fclh 4 8125 5317 = true := by decide +kernel
theorem part_fcli : scan (.fork initial deck) 14 f_fcli 4 9125 5318 = true := by decide +kernel
theorem part_fcll : scan (.fork initial deck) 14 f_fcll 4 12125 5321 = true := by decide +kernel
theorem part_fclm : scan (.fork initial deck) 14 f_fclm 4 13125 5322 = true := by decide +kernel
theorem part_fclp : scan (.fork initial deck) 14 f_fclp 4 16125 5325 = true := by decide +kernel
theorem part_fclq : scan (.fork initial deck) 14 f_fclq 4 17125 5326 = true := by decide +kernel
theorem part_fclr : scan (.fork initial deck) 14 f_fclr 4 18125 5327 = true := by decide +kernel
theorem part_fcl : scan (.fork initial deck) 15 f_fcl 3 1125 531 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fclc
  · apply takeCell
    · decide +kernel
    · exact part_fcld
  · apply takeCell
    · decide +kernel
    · exact part_fcle
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fclg
  · apply takeCell
    · decide +kernel
    · exact part_fclh
  · apply takeCell
    · decide +kernel
    · exact part_fcli
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcll
  · apply takeCell
    · decide +kernel
    · exact part_fclm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fclp
  · apply takeCell
    · decide +kernel
    · exact part_fclq
  · apply takeCell
    · decide +kernel
    · exact part_fclr
  · decide +kernel

theorem part_fcma : scan (.fork initial deck) 14 f_fcma 4 1225 5320 = true := by decide +kernel
theorem part_fcmb : scan (.fork initial deck) 14 f_fcmb 4 2225 5321 = true := by decide +kernel
theorem part_fcmi : scan (.fork initial deck) 14 f_fcmi 4 9225 5328 = true := by decide +kernel
theorem part_fcmj : scan (.fork initial deck) 14 f_fcmj 4 10225 5329 = true := by decide +kernel
theorem part_fcmo : scan (.fork initial deck) 14 f_fcmo 4 15225 5334 = true := by decide +kernel
theorem part_fcm : scan (.fork initial deck) 15 f_fcm 3 1225 532 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fcma
  · apply takeCell
    · decide +kernel
    · exact part_fcmb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcmi
  · apply takeCell
    · decide +kernel
    · exact part_fcmj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fco : scan (.fork initial deck) 15 f_fco 3 1425 534 = true := by decide +kernel
theorem part_fcp : scan (.fork initial deck) 15 f_fcp 3 1525 535 = true := by decide +kernel
theorem part_fcqa : scan (.fork initial deck) 14 f_fcqa 4 1625 5360 = true := by decide +kernel
theorem part_fcqd : scan (.fork initial deck) 14 f_fcqd 4 4625 5363 = true := by decide +kernel
theorem part_fcqe : scan (.fork initial deck) 14 f_fcqe 4 5625 5364 = true := by decide +kernel
theorem part_fcqf : scan (.fork initial deck) 14 f_fcqf 4 6625 5365 = true := by decide +kernel
theorem part_fcqh : scan (.fork initial deck) 14 f_fcqh 4 8625 5367 = true := by decide +kernel
theorem part_fcqi : scan (.fork initial deck) 14 f_fcqi 4 9625 5368 = true := by decide +kernel
theorem part_fcqj : scan (.fork initial deck) 14 f_fcqj 4 10625 5369 = true := by decide +kernel
theorem part_fcqm : scan (.fork initial deck) 14 f_fcqm 4 13625 5372 = true := by decide +kernel
theorem part_fcqr : scan (.fork initial deck) 14 f_fcqr 4 18625 5377 = true := by decide +kernel
theorem part_fcq : scan (.fork initial deck) 15 f_fcq 3 1625 536 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fcqa
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcqd
  · apply takeCell
    · decide +kernel
    · exact part_fcqe
  · apply takeCell
    · decide +kernel
    · exact part_fcqf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcqh
  · apply takeCell
    · decide +kernel
    · exact part_fcqi
  · apply takeCell
    · decide +kernel
    · exact part_fcqj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fcqr
  · decide +kernel

theorem part_fcr : scan (.fork initial deck) 15 f_fcr 3 1725 537 = true := by decide +kernel
theorem part_fcs : scan (.fork initial deck) 15 f_fcs 3 1825 538 = true := by decide +kernel
theorem part_fc : scan (.fork initial deck) 16 f_fc 2 25 52 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fca
  · apply takeCell
    · decide +kernel
    · exact part_fcb
  · apply takeCell
    · decide +kernel
    · exact part_fcc
  · apply takeCell
    · decide +kernel
    · exact part_fcd
  · apply takeCell
    · decide +kernel
    · exact part_fce
  · apply takeCell
    · decide +kernel
    · exact part_fcf
  · apply takeCell
    · decide +kernel
    · exact part_fcg
  · apply takeCell
    · decide +kernel
    · exact part_fch
  · apply takeCell
    · decide +kernel
    · exact part_fci
  · apply takeCell
    · decide +kernel
    · exact part_fcj
  · apply takeCell
    · decide +kernel
    · exact part_fck
  · apply takeCell
    · decide +kernel
    · exact part_fcl
  · apply takeCell
    · decide +kernel
    · exact part_fcm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fco
  · apply takeCell
    · decide +kernel
    · exact part_fcp
  · apply takeCell
    · decide +kernel
    · exact part_fcq
  · apply takeCell
    · decide +kernel
    · exact part_fcr
  · apply takeCell
    · decide +kernel
    · exact part_fcs

theorem part_fda : scan (.fork initial deck) 15 f_fda 3 35 530 = true := by decide +kernel
theorem part_fdb : scan (.fork initial deck) 15 f_fdb 3 135 531 = true := by decide +kernel
theorem part_fdf : scan (.fork initial deck) 15 f_fdf 3 535 535 = true := by decide +kernel
theorem part_fd : scan (.fork initial deck) 16 f_fd 2 35 53 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fda
  · apply takeCell
    · decide +kernel
    · exact part_fdb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fdf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fea : scan (.fork initial deck) 15 f_fea 3 45 540 = true := by decide +kernel
theorem part_feb : scan (.fork initial deck) 15 f_feb 3 145 541 = true := by decide +kernel
theorem part_fec : scan (.fork initial deck) 15 f_fec 3 245 542 = true := by decide +kernel
theorem part_fef : scan (.fork initial deck) 15 f_fef 3 545 545 = true := by decide +kernel
theorem part_feg : scan (.fork initial deck) 15 f_feg 3 645 546 = true := by decide +kernel
theorem part_fej : scan (.fork initial deck) 15 f_fej 3 945 549 = true := by decide +kernel
theorem part_fek : scan (.fork initial deck) 15 f_fek 3 1045 550 = true := by decide +kernel
theorem part_feo : scan (.fork initial deck) 15 f_feo 3 1445 554 = true := by decide +kernel
theorem part_fer : scan (.fork initial deck) 15 f_fer 3 1745 557 = true := by decide +kernel
theorem part_fe : scan (.fork initial deck) 16 f_fe 2 45 54 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fea
  · apply takeCell
    · decide +kernel
    · exact part_feb
  · apply takeCell
    · decide +kernel
    · exact part_fec
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fef
  · apply takeCell
    · decide +kernel
    · exact part_feg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fej
  · apply takeCell
    · decide +kernel
    · exact part_fek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_feo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fer
  · decide +kernel

theorem part_ffa : scan (.fork initial deck) 15 f_ffa 3 55 550 = true := by decide +kernel
theorem part_ffbb : scan (.fork initial deck) 14 f_ffbb 4 1155 5511 = true := by decide +kernel
theorem part_ffbc : scan (.fork initial deck) 14 f_ffbc 4 2155 5512 = true := by decide +kernel
theorem part_ffbf : scan (.fork initial deck) 14 f_ffbf 4 5155 5515 = true := by decide +kernel
theorem part_ffbg : scan (.fork initial deck) 14 f_ffbg 4 6155 5516 = true := by decide +kernel
theorem part_ffbj : scan (.fork initial deck) 14 f_ffbj 4 9155 5519 = true := by decide +kernel
theorem part_ffbk : scan (.fork initial deck) 14 f_ffbk 4 10155 5520 = true := by decide +kernel
theorem part_ffbl : scan (.fork initial deck) 14 f_ffbl 4 11155 5521 = true := by decide +kernel
theorem part_ffbn : scan (.fork initial deck) 14 f_ffbn 4 13155 5523 = true := by decide +kernel
theorem part_ffbp : scan (.fork initial deck) 14 f_ffbp 4 15155 5525 = true := by decide +kernel
theorem part_ffb : scan (.fork initial deck) 15 f_ffb 3 155 551 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffbb
  · apply takeCell
    · decide +kernel
    · exact part_ffbc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffbf
  · apply takeCell
    · decide +kernel
    · exact part_ffbg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffbj
  · apply takeCell
    · decide +kernel
    · exact part_ffbk
  · apply takeCell
    · decide +kernel
    · exact part_ffbl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffbn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffbp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ffc : scan (.fork initial deck) 15 f_ffc 3 255 552 = true := by decide +kernel
theorem part_ffdb : scan (.fork initial deck) 14 f_ffdb 4 1355 5531 = true := by decide +kernel
theorem part_ffdc : scan (.fork initial deck) 14 f_ffdc 4 2355 5532 = true := by decide +kernel
theorem part_ffdf : scan (.fork initial deck) 14 f_ffdf 4 5355 5535 = true := by decide +kernel
theorem part_ffdg : scan (.fork initial deck) 14 f_ffdg 4 6355 5536 = true := by decide +kernel
theorem part_ffdj : scan (.fork initial deck) 14 f_ffdj 4 9355 5539 = true := by decide +kernel
theorem part_ffd : scan (.fork initial deck) 15 f_ffd 3 355 553 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffdb
  · apply takeCell
    · decide +kernel
    · exact part_ffdc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffdf
  · apply takeCell
    · decide +kernel
    · exact part_ffdg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ffea : scan (.fork initial deck) 14 f_ffea 4 455 5540 = true := by decide +kernel
theorem part_ffee : scan (.fork initial deck) 14 f_ffee 4 4455 5544 = true := by decide +kernel
theorem part_ffeg : scan (.fork initial deck) 14 f_ffeg 4 6455 5546 = true := by decide +kernel
theorem part_ffeh : scan (.fork initial deck) 14 f_ffeh 4 7455 5547 = true := by decide +kernel
theorem part_ffej : scan (.fork initial deck) 14 f_ffej 4 9455 5549 = true := by decide +kernel
theorem part_ffe : scan (.fork initial deck) 15 f_ffe 3 455 554 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ffea
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffeg
  · apply takeCell
    · decide +kernel
    · exact part_ffeh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ffff : scan (.fork initial deck) 14 f_ffff 4 5555 5555 = true := by decide +kernel
theorem part_fffg : scan (.fork initial deck) 14 f_fffg 4 6555 5556 = true := by decide +kernel
theorem part_fffj : scan (.fork initial deck) 14 f_fffj 4 9555 5559 = true := by decide +kernel
theorem part_fffk : scan (.fork initial deck) 14 f_fffk 4 10555 5560 = true := by decide +kernel
theorem part_fffs : scan (.fork initial deck) 14 f_fffs 4 18555 5568 = true := by decide +kernel
theorem part_fff : scan (.fork initial deck) 15 f_fff 3 555 555 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffff
  · apply takeCell
    · decide +kernel
    · exact part_fffg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fffj
  · apply takeCell
    · decide +kernel
    · exact part_fffk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fffs

theorem part_ffgc : scan (.fork initial deck) 14 f_ffgc 4 2655 5562 = true := by decide +kernel
theorem part_ffgd : scan (.fork initial deck) 14 f_ffgd 4 3655 5563 = true := by decide +kernel
theorem part_ffgf : scan (.fork initial deck) 14 f_ffgf 4 5655 5565 = true := by decide +kernel
theorem part_ffgg : scan (.fork initial deck) 14 f_ffgg 4 6655 5566 = true := by decide +kernel
theorem part_ffgh : scan (.fork initial deck) 14 f_ffgh 4 7655 5567 = true := by decide +kernel
theorem part_ffgk : scan (.fork initial deck) 14 f_ffgk 4 10655 5570 = true := by decide +kernel
theorem part_ffgl : scan (.fork initial deck) 14 f_ffgl 4 11655 5571 = true := by decide +kernel
theorem part_ffgo : scan (.fork initial deck) 14 f_ffgo 4 14655 5574 = true := by decide +kernel
theorem part_ffg : scan (.fork initial deck) 15 f_ffg 3 655 556 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffgc
  · apply takeCell
    · decide +kernel
    · exact part_ffgd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffgf
  · apply takeCell
    · decide +kernel
    · exact part_ffgg
  · apply takeCell
    · decide +kernel
    · exact part_ffgh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffgk
  · apply takeCell
    · decide +kernel
    · exact part_ffgl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ffh : scan (.fork initial deck) 15 f_ffh 3 755 557 = true := by decide +kernel
theorem part_ffi : scan (.fork initial deck) 15 f_ffi 3 855 558 = true := by decide +kernel
theorem part_ffjc : scan (.fork initial deck) 14 f_ffjc 4 2955 5592 = true := by decide +kernel
theorem part_ffjf : scan (.fork initial deck) 14 f_ffjf 4 5955 5595 = true := by decide +kernel
theorem part_ffjg : scan (.fork initial deck) 14 f_ffjg 4 6955 5596 = true := by decide +kernel
theorem part_ffjj : scan (.fork initial deck) 14 f_ffjj 4 9955 5599 = true := by decide +kernel
theorem part_ffjo : scan (.fork initial deck) 14 f_ffjo 4 14955 5604 = true := by decide +kernel
theorem part_ffjq : scan (.fork initial deck) 14 f_ffjq 4 16955 5606 = true := by decide +kernel
theorem part_ffjs : scan (.fork initial deck) 14 f_ffjs 4 18955 5608 = true := by decide +kernel
theorem part_ffj : scan (.fork initial deck) 15 f_ffj 3 955 559 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffjf
  · apply takeCell
    · decide +kernel
    · exact part_ffjg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffjo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffjq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffjs

theorem part_ffkb : scan (.fork initial deck) 14 f_ffkb 4 2055 5601 = true := by decide +kernel
theorem part_ffkc : scan (.fork initial deck) 14 f_ffkc 4 3055 5602 = true := by decide +kernel
theorem part_ffkd : scan (.fork initial deck) 14 f_ffkd 4 4055 5603 = true := by decide +kernel
theorem part_ffkg : scan (.fork initial deck) 14 f_ffkg 4 7055 5606 = true := by decide +kernel
theorem part_ffkk : scan (.fork initial deck) 14 f_ffkk 4 11055 5610 = true := by decide +kernel
theorem part_ffko : scan (.fork initial deck) 14 f_ffko 4 15055 5614 = true := by decide +kernel
theorem part_ffkp : scan (.fork initial deck) 14 f_ffkp 4 16055 5615 = true := by decide +kernel
theorem part_ffks : scan (.fork initial deck) 14 f_ffks 4 19055 5618 = true := by decide +kernel
theorem part_ffk : scan (.fork initial deck) 15 f_ffk 3 1055 560 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffkb
  · apply takeCell
    · decide +kernel
    · exact part_ffkc
  · apply takeCell
    · decide +kernel
    · exact part_ffkd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffko
  · apply takeCell
    · decide +kernel
    · exact part_ffkp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffks

theorem part_ffl : scan (.fork initial deck) 15 f_ffl 3 1155 561 = true := by decide +kernel
theorem part_ffm : scan (.fork initial deck) 15 f_ffm 3 1255 562 = true := by decide +kernel
theorem part_ffnn : scan (.fork initial deck) 14 f_ffnn 4 14355 5643 = true := by decide +kernel
theorem part_ffno : scan (.fork initial deck) 14 f_ffno 4 15355 5644 = true := by decide +kernel
theorem part_ffnr : scan (.fork initial deck) 14 f_ffnr 4 18355 5647 = true := by decide +kernel
theorem part_ffns : scan (.fork initial deck) 14 f_ffns 4 19355 5648 = true := by decide +kernel
theorem part_ffn : scan (.fork initial deck) 15 f_ffn 3 1355 563 = true := by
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
    · exact part_ffnn
  · apply takeCell
    · decide +kernel
    · exact part_ffno
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffnr
  · apply takeCell
    · decide +kernel
    · exact part_ffns

theorem part_ffoa : scan (.fork initial deck) 14 f_ffoa 4 1455 5640 = true := by decide +kernel
theorem part_ffoc : scan (.fork initial deck) 14 f_ffoc 4 3455 5642 = true := by decide +kernel
theorem part_ffof : scan (.fork initial deck) 14 f_ffof 4 6455 5645 = true := by decide +kernel
theorem part_ffog : scan (.fork initial deck) 14 f_ffog 4 7455 5646 = true := by decide +kernel
theorem part_ffoh : scan (.fork initial deck) 14 f_ffoh 4 8455 5647 = true := by decide +kernel
theorem part_ffok : scan (.fork initial deck) 14 f_ffok 4 11455 5650 = true := by decide +kernel
theorem part_ffoof : scan (.fork initial deck) 13 f_ffoof 5 65455 56545 = true := by decide +kernel
theorem part_ffoog : scan (.fork initial deck) 13 f_ffoog 5 75455 56546 = true := by decide +kernel
theorem part_ffooj : scan (.fork initial deck) 13 f_ffooj 5 105455 56549 = true := by decide +kernel
theorem part_ffook : scan (.fork initial deck) 13 f_ffook 5 115455 56550 = true := by decide +kernel
theorem part_ffooo : scan (.fork initial deck) 13 f_ffooo 5 155455 56554 = true := by decide +kernel
theorem part_ffoop : scan (.fork initial deck) 13 f_ffoop 5 165455 56555 = true := by decide +kernel
theorem part_ffoo : scan (.fork initial deck) 14 f_ffoo 4 15455 5654 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffoof
  · apply takeCell
    · decide +kernel
    · exact part_ffoog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffooj
  · apply takeCell
    · decide +kernel
    · exact part_ffook
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffooo
  · apply takeCell
    · decide +kernel
    · exact part_ffoop
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ffop : scan (.fork initial deck) 14 f_ffop 4 16455 5655 = true := by decide +kernel
theorem part_ffoq : scan (.fork initial deck) 14 f_ffoq 4 17455 5656 = true := by decide +kernel
theorem part_ffos : scan (.fork initial deck) 14 f_ffos 4 19455 5658 = true := by decide +kernel
theorem part_ffo : scan (.fork initial deck) 15 f_ffo 3 1455 564 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ffoa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffoc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffof
  · apply takeCell
    · decide +kernel
    · exact part_ffog
  · apply takeCell
    · decide +kernel
    · exact part_ffoh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffok
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffoo
  · apply takeCell
    · decide +kernel
    · exact part_ffop
  · apply takeCell
    · decide +kernel
    · exact part_ffoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffos

theorem part_ffpd : scan (.fork initial deck) 14 f_ffpd 4 4555 5653 = true := by decide +kernel
theorem part_ffpe : scan (.fork initial deck) 14 f_ffpe 4 5555 5654 = true := by decide +kernel
theorem part_ffph : scan (.fork initial deck) 14 f_ffph 4 8555 5657 = true := by decide +kernel
theorem part_ffpi : scan (.fork initial deck) 14 f_ffpi 4 9555 5658 = true := by decide +kernel
theorem part_ffpj : scan (.fork initial deck) 14 f_ffpj 4 10555 5659 = true := by decide +kernel
theorem part_ffpl : scan (.fork initial deck) 14 f_ffpl 4 12555 5661 = true := by decide +kernel
theorem part_ffpm : scan (.fork initial deck) 14 f_ffpm 4 13555 5662 = true := by decide +kernel
theorem part_ffp : scan (.fork initial deck) 15 f_ffp 3 1555 565 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffpd
  · apply takeCell
    · decide +kernel
    · exact part_ffpe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffph
  · apply takeCell
    · decide +kernel
    · exact part_ffpi
  · apply takeCell
    · decide +kernel
    · exact part_ffpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffpl
  · apply takeCell
    · decide +kernel
    · exact part_ffpm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ffq : scan (.fork initial deck) 15 f_ffq 3 1655 566 = true := by decide +kernel
theorem part_ffr : scan (.fork initial deck) 15 f_ffr 3 1755 567 = true := by decide +kernel
theorem part_ffsb : scan (.fork initial deck) 14 f_ffsb 4 2855 5681 = true := by decide +kernel
theorem part_ffsc : scan (.fork initial deck) 14 f_ffsc 4 3855 5682 = true := by decide +kernel
theorem part_ffsd : scan (.fork initial deck) 14 f_ffsd 4 4855 5683 = true := by decide +kernel
theorem part_ffsf : scan (.fork initial deck) 14 f_ffsf 4 6855 5685 = true := by decide +kernel
theorem part_ffsg : scan (.fork initial deck) 14 f_ffsg 4 7855 5686 = true := by decide +kernel
theorem part_ffsk : scan (.fork initial deck) 14 f_ffsk 4 11855 5690 = true := by decide +kernel
theorem part_ffso : scan (.fork initial deck) 14 f_ffso 4 15855 5694 = true := by decide +kernel
theorem part_ffss : scan (.fork initial deck) 14 f_ffss 4 19855 5698 = true := by decide +kernel
theorem part_ffs : scan (.fork initial deck) 15 f_ffs 3 1855 568 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffsb
  · apply takeCell
    · decide +kernel
    · exact part_ffsc
  · apply takeCell
    · decide +kernel
    · exact part_ffsd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffsf
  · apply takeCell
    · decide +kernel
    · exact part_ffsg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffsk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ffss

theorem part_ff : scan (.fork initial deck) 16 f_ff 2 55 55 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ffa
  · apply takeCell
    · decide +kernel
    · exact part_ffb
  · apply takeCell
    · decide +kernel
    · exact part_ffc
  · apply takeCell
    · decide +kernel
    · exact part_ffd
  · apply takeCell
    · decide +kernel
    · exact part_ffe
  · apply takeCell
    · decide +kernel
    · exact part_fff
  · apply takeCell
    · decide +kernel
    · exact part_ffg
  · apply takeCell
    · decide +kernel
    · exact part_ffh
  · apply takeCell
    · decide +kernel
    · exact part_ffi
  · apply takeCell
    · decide +kernel
    · exact part_ffj
  · apply takeCell
    · decide +kernel
    · exact part_ffk
  · apply takeCell
    · decide +kernel
    · exact part_ffl
  · apply takeCell
    · decide +kernel
    · exact part_ffm
  · apply takeCell
    · decide +kernel
    · exact part_ffn
  · apply takeCell
    · decide +kernel
    · exact part_ffo
  · apply takeCell
    · decide +kernel
    · exact part_ffp
  · apply takeCell
    · decide +kernel
    · exact part_ffq
  · apply takeCell
    · decide +kernel
    · exact part_ffr
  · apply takeCell
    · decide +kernel
    · exact part_ffs

theorem part_fga : scan (.fork initial deck) 15 f_fga 3 65 560 = true := by decide +kernel
theorem part_fgba : scan (.fork initial deck) 14 f_fgba 4 165 5610 = true := by decide +kernel
theorem part_fgbb : scan (.fork initial deck) 14 f_fgbb 4 1165 5611 = true := by decide +kernel
theorem part_fgbf : scan (.fork initial deck) 14 f_fgbf 4 5165 5615 = true := by decide +kernel
theorem part_fgb : scan (.fork initial deck) 15 f_fgb 3 165 561 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgba
  · apply takeCell
    · decide +kernel
    · exact part_fgbb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgbf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgca : scan (.fork initial deck) 14 f_fgca 4 265 5620 = true := by decide +kernel
theorem part_fgcb : scan (.fork initial deck) 14 f_fgcb 4 1265 5621 = true := by decide +kernel
theorem part_fgcc : scan (.fork initial deck) 14 f_fgcc 4 2265 5622 = true := by decide +kernel
theorem part_fgcd : scan (.fork initial deck) 14 f_fgcd 4 3265 5623 = true := by decide +kernel
theorem part_fgcf : scan (.fork initial deck) 14 f_fgcf 4 5265 5625 = true := by decide +kernel
theorem part_fgcg : scan (.fork initial deck) 14 f_fgcg 4 6265 5626 = true := by decide +kernel
theorem part_fgch : scan (.fork initial deck) 14 f_fgch 4 7265 5627 = true := by decide +kernel
theorem part_fgci : scan (.fork initial deck) 14 f_fgci 4 8265 5628 = true := by decide +kernel
theorem part_fgcj : scan (.fork initial deck) 14 f_fgcj 4 9265 5629 = true := by decide +kernel
theorem part_fgc : scan (.fork initial deck) 15 f_fgc 3 265 562 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgca
  · apply takeCell
    · decide +kernel
    · exact part_fgcb
  · apply takeCell
    · decide +kernel
    · exact part_fgcc
  · apply takeCell
    · decide +kernel
    · exact part_fgcd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgcf
  · apply takeCell
    · decide +kernel
    · exact part_fgcg
  · apply takeCell
    · decide +kernel
    · exact part_fgch
  · apply takeCell
    · decide +kernel
    · exact part_fgci
  · apply takeCell
    · decide +kernel
    · exact part_fgcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgda : scan (.fork initial deck) 14 f_fgda 4 365 5630 = true := by decide +kernel
theorem part_fgdd : scan (.fork initial deck) 14 f_fgdd 4 3365 5633 = true := by decide +kernel
theorem part_fgde : scan (.fork initial deck) 14 f_fgde 4 4365 5634 = true := by decide +kernel
theorem part_fgdf : scan (.fork initial deck) 14 f_fgdf 4 5365 5635 = true := by decide +kernel
theorem part_fgdg : scan (.fork initial deck) 14 f_fgdg 4 6365 5636 = true := by decide +kernel
theorem part_fgdh : scan (.fork initial deck) 14 f_fgdh 4 7365 5637 = true := by decide +kernel
theorem part_fgdi : scan (.fork initial deck) 14 f_fgdi 4 8365 5638 = true := by decide +kernel
theorem part_fgdj : scan (.fork initial deck) 14 f_fgdj 4 9365 5639 = true := by decide +kernel
theorem part_fgdn : scan (.fork initial deck) 14 f_fgdn 4 13365 5643 = true := by decide +kernel
theorem part_fgdp : scan (.fork initial deck) 14 f_fgdp 4 15365 5645 = true := by decide +kernel
theorem part_fgd : scan (.fork initial deck) 15 f_fgd 3 365 563 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgda
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgdd
  · apply takeCell
    · decide +kernel
    · exact part_fgde
  · apply takeCell
    · decide +kernel
    · exact part_fgdf
  · apply takeCell
    · decide +kernel
    · exact part_fgdg
  · apply takeCell
    · decide +kernel
    · exact part_fgdh
  · apply takeCell
    · decide +kernel
    · exact part_fgdi
  · apply takeCell
    · decide +kernel
    · exact part_fgdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgdn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgdp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgeb : scan (.fork initial deck) 14 f_fgeb 4 1465 5641 = true := by decide +kernel
theorem part_fgeg : scan (.fork initial deck) 14 f_fgeg 4 6465 5646 = true := by decide +kernel
theorem part_fgeh : scan (.fork initial deck) 14 f_fgeh 4 7465 5647 = true := by decide +kernel
theorem part_fgej : scan (.fork initial deck) 14 f_fgej 4 9465 5649 = true := by decide +kernel
theorem part_fgel : scan (.fork initial deck) 14 f_fgel 4 11465 5651 = true := by decide +kernel
theorem part_fge : scan (.fork initial deck) 15 f_fge 3 465 564 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgeb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgeg
  · apply takeCell
    · decide +kernel
    · exact part_fgeh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgfe : scan (.fork initial deck) 14 f_fgfe 4 4565 5654 = true := by decide +kernel
theorem part_fgff : scan (.fork initial deck) 14 f_fgff 4 5565 5655 = true := by decide +kernel
theorem part_fgfg : scan (.fork initial deck) 14 f_fgfg 4 6565 5656 = true := by decide +kernel
theorem part_fgfh : scan (.fork initial deck) 14 f_fgfh 4 7565 5657 = true := by decide +kernel
theorem part_fgfi : scan (.fork initial deck) 14 f_fgfi 4 8565 5658 = true := by decide +kernel
theorem part_fgfj : scan (.fork initial deck) 14 f_fgfj 4 9565 5659 = true := by decide +kernel
theorem part_fgf : scan (.fork initial deck) 15 f_fgf 3 565 565 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgfe
  · apply takeCell
    · decide +kernel
    · exact part_fgff
  · apply takeCell
    · decide +kernel
    · exact part_fgfg
  · apply takeCell
    · decide +kernel
    · exact part_fgfh
  · apply takeCell
    · decide +kernel
    · exact part_fgfi
  · apply takeCell
    · decide +kernel
    · exact part_fgfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fggc : scan (.fork initial deck) 14 f_fggc 4 2665 5662 = true := by decide +kernel
theorem part_fgge : scan (.fork initial deck) 14 f_fgge 4 4665 5664 = true := by decide +kernel
theorem part_fggf : scan (.fork initial deck) 14 f_fggf 4 5665 5665 = true := by decide +kernel
theorem part_fggg : scan (.fork initial deck) 14 f_fggg 4 6665 5666 = true := by decide +kernel
theorem part_fggh : scan (.fork initial deck) 14 f_fggh 4 7665 5667 = true := by decide +kernel
theorem part_fggi : scan (.fork initial deck) 14 f_fggi 4 8665 5668 = true := by decide +kernel
theorem part_fggj : scan (.fork initial deck) 14 f_fggj 4 9665 5669 = true := by decide +kernel
theorem part_fggk : scan (.fork initial deck) 14 f_fggk 4 10665 5670 = true := by decide +kernel
theorem part_fggl : scan (.fork initial deck) 14 f_fggl 4 11665 5671 = true := by decide +kernel
theorem part_fggm : scan (.fork initial deck) 14 f_fggm 4 12665 5672 = true := by decide +kernel
theorem part_fggo : scan (.fork initial deck) 14 f_fggo 4 14665 5674 = true := by decide +kernel
theorem part_fggp : scan (.fork initial deck) 14 f_fggp 4 15665 5675 = true := by decide +kernel
theorem part_fgg : scan (.fork initial deck) 15 f_fgg 3 665 566 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fggc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgge
  · apply takeCell
    · decide +kernel
    · exact part_fggf
  · apply takeCell
    · decide +kernel
    · exact part_fggg
  · apply takeCell
    · decide +kernel
    · exact part_fggh
  · apply takeCell
    · decide +kernel
    · exact part_fggi
  · apply takeCell
    · decide +kernel
    · exact part_fggj
  · apply takeCell
    · decide +kernel
    · exact part_fggk
  · apply takeCell
    · decide +kernel
    · exact part_fggl
  · apply takeCell
    · decide +kernel
    · exact part_fggm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fggo
  · apply takeCell
    · decide +kernel
    · exact part_fggp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgha : scan (.fork initial deck) 14 f_fgha 4 765 5670 = true := by decide +kernel
theorem part_fghd : scan (.fork initial deck) 14 f_fghd 4 3765 5673 = true := by decide +kernel
theorem part_fghe : scan (.fork initial deck) 14 f_fghe 4 4765 5674 = true := by decide +kernel
theorem part_fghg : scan (.fork initial deck) 14 f_fghg 4 6765 5676 = true := by decide +kernel
theorem part_fghh : scan (.fork initial deck) 14 f_fghh 4 7765 5677 = true := by decide +kernel
theorem part_fghi : scan (.fork initial deck) 14 f_fghi 4 8765 5678 = true := by decide +kernel
theorem part_fghj : scan (.fork initial deck) 14 f_fghj 4 9765 5679 = true := by decide +kernel
theorem part_fghl : scan (.fork initial deck) 14 f_fghl 4 11765 5681 = true := by decide +kernel
theorem part_fghm : scan (.fork initial deck) 14 f_fghm 4 12765 5682 = true := by decide +kernel
theorem part_fghp : scan (.fork initial deck) 14 f_fghp 4 15765 5685 = true := by decide +kernel
theorem part_fghq : scan (.fork initial deck) 14 f_fghq 4 16765 5686 = true := by decide +kernel
theorem part_fgh : scan (.fork initial deck) 15 f_fgh 3 765 567 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgha
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fghd
  · apply takeCell
    · decide +kernel
    · exact part_fghe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fghg
  · apply takeCell
    · decide +kernel
    · exact part_fghh
  · apply takeCell
    · decide +kernel
    · exact part_fghi
  · apply takeCell
    · decide +kernel
    · exact part_fghj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fghl
  · apply takeCell
    · decide +kernel
    · exact part_fghm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fghp
  · apply takeCell
    · decide +kernel
    · exact part_fghq
  · decide +kernel
  · decide +kernel

theorem part_fgia : scan (.fork initial deck) 14 f_fgia 4 865 5680 = true := by decide +kernel
theorem part_fgib : scan (.fork initial deck) 14 f_fgib 4 1865 5681 = true := by decide +kernel
theorem part_fgif : scan (.fork initial deck) 14 f_fgif 4 5865 5685 = true := by decide +kernel
theorem part_fgig : scan (.fork initial deck) 14 f_fgig 4 6865 5686 = true := by decide +kernel
theorem part_fgih : scan (.fork initial deck) 14 f_fgih 4 7865 5687 = true := by decide +kernel
theorem part_fgil : scan (.fork initial deck) 14 f_fgil 4 11865 5691 = true := by decide +kernel
theorem part_fgio : scan (.fork initial deck) 14 f_fgio 4 14865 5694 = true := by decide +kernel
theorem part_fgi : scan (.fork initial deck) 15 f_fgi 3 865 568 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgia
  · apply takeCell
    · decide +kernel
    · exact part_fgib
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgif
  · apply takeCell
    · decide +kernel
    · exact part_fgig
  · apply takeCell
    · decide +kernel
    · exact part_fgih
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgil
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgjc : scan (.fork initial deck) 14 f_fgjc 4 2965 5692 = true := by decide +kernel
theorem part_fgjd : scan (.fork initial deck) 14 f_fgjd 4 3965 5693 = true := by decide +kernel
theorem part_fgje : scan (.fork initial deck) 14 f_fgje 4 4965 5694 = true := by decide +kernel
theorem part_fgjg : scan (.fork initial deck) 14 f_fgjg 4 6965 5696 = true := by decide +kernel
theorem part_fgji : scan (.fork initial deck) 14 f_fgji 4 8965 5698 = true := by decide +kernel
theorem part_fgjj : scan (.fork initial deck) 14 f_fgjj 4 9965 5699 = true := by decide +kernel
theorem part_fgjl : scan (.fork initial deck) 14 f_fgjl 4 11965 5701 = true := by decide +kernel
theorem part_fgjm : scan (.fork initial deck) 14 f_fgjm 4 12965 5702 = true := by decide +kernel
theorem part_fgjn : scan (.fork initial deck) 14 f_fgjn 4 13965 5703 = true := by decide +kernel
theorem part_fgjq : scan (.fork initial deck) 14 f_fgjq 4 16965 5706 = true := by decide +kernel
theorem part_fgjr : scan (.fork initial deck) 14 f_fgjr 4 17965 5707 = true := by decide +kernel
theorem part_fgj : scan (.fork initial deck) 15 f_fgj 3 965 569 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgjc
  · apply takeCell
    · decide +kernel
    · exact part_fgjd
  · apply takeCell
    · decide +kernel
    · exact part_fgje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgjg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgji
  · apply takeCell
    · decide +kernel
    · exact part_fgjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgjl
  · apply takeCell
    · decide +kernel
    · exact part_fgjm
  · apply takeCell
    · decide +kernel
    · exact part_fgjn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgjq
  · apply takeCell
    · decide +kernel
    · exact part_fgjr
  · decide +kernel

theorem part_fgk : scan (.fork initial deck) 15 f_fgk 3 1065 570 = true := by decide +kernel
theorem part_fgle : scan (.fork initial deck) 14 f_fgle 4 5165 5714 = true := by decide +kernel
theorem part_fgll : scan (.fork initial deck) 14 f_fgll 4 12165 5721 = true := by decide +kernel
theorem part_fglm : scan (.fork initial deck) 14 f_fglm 4 13165 5722 = true := by decide +kernel
theorem part_fglp : scan (.fork initial deck) 14 f_fglp 4 16165 5725 = true := by decide +kernel
theorem part_fglq : scan (.fork initial deck) 14 f_fglq 4 17165 5726 = true := by decide +kernel
theorem part_fgl : scan (.fork initial deck) 15 f_fgl 3 1165 571 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgle
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgll
  · apply takeCell
    · decide +kernel
    · exact part_fglm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fglp
  · apply takeCell
    · decide +kernel
    · exact part_fglq
  · decide +kernel
  · decide +kernel

theorem part_fgm : scan (.fork initial deck) 15 f_fgm 3 1265 572 = true := by decide +kernel
theorem part_fgn : scan (.fork initial deck) 15 f_fgn 3 1365 573 = true := by decide +kernel
theorem part_fgo : scan (.fork initial deck) 15 f_fgo 3 1465 574 = true := by decide +kernel
theorem part_fgpa : scan (.fork initial deck) 14 f_fgpa 4 1565 5750 = true := by decide +kernel
theorem part_fgpc : scan (.fork initial deck) 14 f_fgpc 4 3565 5752 = true := by decide +kernel
theorem part_fgpd : scan (.fork initial deck) 14 f_fgpd 4 4565 5753 = true := by decide +kernel
theorem part_fgpe : scan (.fork initial deck) 14 f_fgpe 4 5565 5754 = true := by decide +kernel
theorem part_fgph : scan (.fork initial deck) 14 f_fgph 4 8565 5757 = true := by decide +kernel
theorem part_fgpi : scan (.fork initial deck) 14 f_fgpi 4 9565 5758 = true := by decide +kernel
theorem part_fgpk : scan (.fork initial deck) 14 f_fgpk 4 11565 5760 = true := by decide +kernel
theorem part_fgpl : scan (.fork initial deck) 14 f_fgpl 4 12565 5761 = true := by decide +kernel
theorem part_fgppg : scan (.fork initial deck) 13 f_fgppg 5 76565 57656 = true := by decide +kernel
theorem part_fgpph : scan (.fork initial deck) 13 f_fgpph 5 86565 57657 = true := by decide +kernel
theorem part_fgppi : scan (.fork initial deck) 13 f_fgppi 5 96565 57658 = true := by decide +kernel
theorem part_fgppo : scan (.fork initial deck) 13 f_fgppo 5 156565 57664 = true := by decide +kernel
theorem part_fgppp : scan (.fork initial deck) 13 f_fgppp 5 166565 57665 = true := by decide +kernel
theorem part_fgpp : scan (.fork initial deck) 14 f_fgpp 4 16565 5765 = true := by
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
    · exact part_fgppg
  · apply takeCell
    · decide +kernel
    · exact part_fgpph
  · apply takeCell
    · decide +kernel
    · exact part_fgppi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgppo
  · apply takeCell
    · decide +kernel
    · exact part_fgppp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fgpq : scan (.fork initial deck) 14 f_fgpq 4 17565 5766 = true := by decide +kernel
theorem part_fgp : scan (.fork initial deck) 15 f_fgp 3 1565 575 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgpa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgpc
  · apply takeCell
    · decide +kernel
    · exact part_fgpd
  · apply takeCell
    · decide +kernel
    · exact part_fgpe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgph
  · apply takeCell
    · decide +kernel
    · exact part_fgpi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgpk
  · apply takeCell
    · decide +kernel
    · exact part_fgpl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgpp
  · apply takeCell
    · decide +kernel
    · exact part_fgpq
  · decide +kernel
  · decide +kernel

theorem part_fgqa : scan (.fork initial deck) 14 f_fgqa 4 1665 5760 = true := by decide +kernel
theorem part_fgqb : scan (.fork initial deck) 14 f_fgqb 4 2665 5761 = true := by decide +kernel
theorem part_fgqe : scan (.fork initial deck) 14 f_fgqe 4 5665 5764 = true := by decide +kernel
theorem part_fgqf : scan (.fork initial deck) 14 f_fgqf 4 6665 5765 = true := by decide +kernel
theorem part_fgqj : scan (.fork initial deck) 14 f_fgqj 4 10665 5769 = true := by decide +kernel
theorem part_fgqn : scan (.fork initial deck) 14 f_fgqn 4 14665 5773 = true := by decide +kernel
theorem part_fgq : scan (.fork initial deck) 15 f_fgq 3 1665 576 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fgqa
  · apply takeCell
    · decide +kernel
    · exact part_fgqb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgqe
  · apply takeCell
    · decide +kernel
    · exact part_fgqf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fgqn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fg : scan (.fork initial deck) 16 f_fg 2 65 56 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fga
  · apply takeCell
    · decide +kernel
    · exact part_fgb
  · apply takeCell
    · decide +kernel
    · exact part_fgc
  · apply takeCell
    · decide +kernel
    · exact part_fgd
  · apply takeCell
    · decide +kernel
    · exact part_fge
  · apply takeCell
    · decide +kernel
    · exact part_fgf
  · apply takeCell
    · decide +kernel
    · exact part_fgg
  · apply takeCell
    · decide +kernel
    · exact part_fgh
  · apply takeCell
    · decide +kernel
    · exact part_fgi
  · apply takeCell
    · decide +kernel
    · exact part_fgj
  · apply takeCell
    · decide +kernel
    · exact part_fgk
  · apply takeCell
    · decide +kernel
    · exact part_fgl
  · apply takeCell
    · decide +kernel
    · exact part_fgm
  · apply takeCell
    · decide +kernel
    · exact part_fgn
  · apply takeCell
    · decide +kernel
    · exact part_fgo
  · apply takeCell
    · decide +kernel
    · exact part_fgp
  · apply takeCell
    · decide +kernel
    · exact part_fgq
  · decide +kernel
  · decide +kernel

theorem part_fhaa : scan (.fork initial deck) 14 f_fhaa 4 75 5700 = true := by decide +kernel
theorem part_fhab : scan (.fork initial deck) 14 f_fhab 4 1075 5701 = true := by decide +kernel
theorem part_fhae : scan (.fork initial deck) 14 f_fhae 4 4075 5704 = true := by decide +kernel
theorem part_fhaf : scan (.fork initial deck) 14 f_fhaf 4 5075 5705 = true := by decide +kernel
theorem part_fhag : scan (.fork initial deck) 14 f_fhag 4 6075 5706 = true := by decide +kernel
theorem part_fhai : scan (.fork initial deck) 14 f_fhai 4 8075 5708 = true := by decide +kernel
theorem part_fhaj : scan (.fork initial deck) 14 f_fhaj 4 9075 5709 = true := by decide +kernel
theorem part_fhak : scan (.fork initial deck) 14 f_fhak 4 10075 5710 = true := by decide +kernel
theorem part_fhao : scan (.fork initial deck) 14 f_fhao 4 14075 5714 = true := by decide +kernel
theorem part_fhar : scan (.fork initial deck) 14 f_fhar 4 17075 5717 = true := by decide +kernel
theorem part_fhas : scan (.fork initial deck) 14 f_fhas 4 18075 5718 = true := by decide +kernel
theorem part_fha : scan (.fork initial deck) 15 f_fha 3 75 570 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fhaa
  · apply takeCell
    · decide +kernel
    · exact part_fhab
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhae
  · apply takeCell
    · decide +kernel
    · exact part_fhaf
  · apply takeCell
    · decide +kernel
    · exact part_fhag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhai
  · apply takeCell
    · decide +kernel
    · exact part_fhaj
  · apply takeCell
    · decide +kernel
    · exact part_fhak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhao
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhar
  · apply takeCell
    · decide +kernel
    · exact part_fhas

theorem part_fhbd : scan (.fork initial deck) 14 f_fhbd 4 3175 5713 = true := by decide +kernel
theorem part_fhbe : scan (.fork initial deck) 14 f_fhbe 4 4175 5714 = true := by decide +kernel
theorem part_fhbh : scan (.fork initial deck) 14 f_fhbh 4 7175 5717 = true := by decide +kernel
theorem part_fhbi : scan (.fork initial deck) 14 f_fhbi 4 8175 5718 = true := by decide +kernel
theorem part_fhbj : scan (.fork initial deck) 14 f_fhbj 4 9175 5719 = true := by decide +kernel
theorem part_fhbq : scan (.fork initial deck) 14 f_fhbq 4 16175 5726 = true := by decide +kernel
theorem part_fhbr : scan (.fork initial deck) 14 f_fhbr 4 17175 5727 = true := by decide +kernel
theorem part_fhb : scan (.fork initial deck) 15 f_fhb 3 175 571 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhbd
  · apply takeCell
    · decide +kernel
    · exact part_fhbe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhbh
  · apply takeCell
    · decide +kernel
    · exact part_fhbi
  · apply takeCell
    · decide +kernel
    · exact part_fhbj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhbq
  · apply takeCell
    · decide +kernel
    · exact part_fhbr
  · decide +kernel

theorem part_fhca : scan (.fork initial deck) 14 f_fhca 4 275 5720 = true := by decide +kernel
theorem part_fhcb : scan (.fork initial deck) 14 f_fhcb 4 1275 5721 = true := by decide +kernel
theorem part_fhcc : scan (.fork initial deck) 14 f_fhcc 4 2275 5722 = true := by decide +kernel
theorem part_fhcd : scan (.fork initial deck) 14 f_fhcd 4 3275 5723 = true := by decide +kernel
theorem part_fhce : scan (.fork initial deck) 14 f_fhce 4 4275 5724 = true := by decide +kernel
theorem part_fhcf : scan (.fork initial deck) 14 f_fhcf 4 5275 5725 = true := by decide +kernel
theorem part_fhcg : scan (.fork initial deck) 14 f_fhcg 4 6275 5726 = true := by decide +kernel
theorem part_fhch : scan (.fork initial deck) 14 f_fhch 4 7275 5727 = true := by decide +kernel
theorem part_fhci : scan (.fork initial deck) 14 f_fhci 4 8275 5728 = true := by decide +kernel
theorem part_fhcj : scan (.fork initial deck) 14 f_fhcj 4 9275 5729 = true := by decide +kernel
theorem part_fhck : scan (.fork initial deck) 14 f_fhck 4 10275 5730 = true := by decide +kernel
theorem part_fhcn : scan (.fork initial deck) 14 f_fhcn 4 13275 5733 = true := by decide +kernel
theorem part_fhc : scan (.fork initial deck) 15 f_fhc 3 275 572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fhca
  · apply takeCell
    · decide +kernel
    · exact part_fhcb
  · apply takeCell
    · decide +kernel
    · exact part_fhcc
  · apply takeCell
    · decide +kernel
    · exact part_fhcd
  · apply takeCell
    · decide +kernel
    · exact part_fhce
  · apply takeCell
    · decide +kernel
    · exact part_fhcf
  · apply takeCell
    · decide +kernel
    · exact part_fhcg
  · apply takeCell
    · decide +kernel
    · exact part_fhch
  · apply takeCell
    · decide +kernel
    · exact part_fhci
  · apply takeCell
    · decide +kernel
    · exact part_fhcj
  · apply takeCell
    · decide +kernel
    · exact part_fhck
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhcn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhd : scan (.fork initial deck) 15 f_fhd 3 375 573 = true := by decide +kernel
theorem part_fhec : scan (.fork initial deck) 14 f_fhec 4 2475 5742 = true := by decide +kernel
theorem part_fhed : scan (.fork initial deck) 14 f_fhed 4 3475 5743 = true := by decide +kernel
theorem part_fhee : scan (.fork initial deck) 14 f_fhee 4 4475 5744 = true := by decide +kernel
theorem part_fhef : scan (.fork initial deck) 14 f_fhef 4 5475 5745 = true := by decide +kernel
theorem part_fheg : scan (.fork initial deck) 14 f_fheg 4 6475 5746 = true := by decide +kernel
theorem part_fheh : scan (.fork initial deck) 14 f_fheh 4 7475 5747 = true := by decide +kernel
theorem part_fhei : scan (.fork initial deck) 14 f_fhei 4 8475 5748 = true := by decide +kernel
theorem part_fhej : scan (.fork initial deck) 14 f_fhej 4 9475 5749 = true := by decide +kernel
theorem part_fhel : scan (.fork initial deck) 14 f_fhel 4 11475 5751 = true := by decide +kernel
theorem part_fhe : scan (.fork initial deck) 15 f_fhe 3 475 574 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhec
  · apply takeCell
    · decide +kernel
    · exact part_fhed
  · apply takeCell
    · decide +kernel
    · exact part_fhee
  · apply takeCell
    · decide +kernel
    · exact part_fhef
  · apply takeCell
    · decide +kernel
    · exact part_fheg
  · apply takeCell
    · decide +kernel
    · exact part_fheh
  · apply takeCell
    · decide +kernel
    · exact part_fhei
  · apply takeCell
    · decide +kernel
    · exact part_fhej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhfd : scan (.fork initial deck) 14 f_fhfd 4 3575 5753 = true := by decide +kernel
theorem part_fhfe : scan (.fork initial deck) 14 f_fhfe 4 4575 5754 = true := by decide +kernel
theorem part_fhff : scan (.fork initial deck) 14 f_fhff 4 5575 5755 = true := by decide +kernel
theorem part_fhfg : scan (.fork initial deck) 14 f_fhfg 4 6575 5756 = true := by decide +kernel
theorem part_fhfh : scan (.fork initial deck) 14 f_fhfh 4 7575 5757 = true := by decide +kernel
theorem part_fhfi : scan (.fork initial deck) 14 f_fhfi 4 8575 5758 = true := by decide +kernel
theorem part_fhfj : scan (.fork initial deck) 14 f_fhfj 4 9575 5759 = true := by decide +kernel
theorem part_fhfk : scan (.fork initial deck) 14 f_fhfk 4 10575 5760 = true := by decide +kernel
theorem part_fhfl : scan (.fork initial deck) 14 f_fhfl 4 11575 5761 = true := by decide +kernel
theorem part_fhfm : scan (.fork initial deck) 14 f_fhfm 4 12575 5762 = true := by decide +kernel
theorem part_fhf : scan (.fork initial deck) 15 f_fhf 3 575 575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhfd
  · apply takeCell
    · decide +kernel
    · exact part_fhfe
  · apply takeCell
    · decide +kernel
    · exact part_fhff
  · apply takeCell
    · decide +kernel
    · exact part_fhfg
  · apply takeCell
    · decide +kernel
    · exact part_fhfh
  · apply takeCell
    · decide +kernel
    · exact part_fhfi
  · apply takeCell
    · decide +kernel
    · exact part_fhfj
  · apply takeCell
    · decide +kernel
    · exact part_fhfk
  · apply takeCell
    · decide +kernel
    · exact part_fhfl
  · apply takeCell
    · decide +kernel
    · exact part_fhfm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhge : scan (.fork initial deck) 14 f_fhge 4 4675 5764 = true := by decide +kernel
theorem part_fhgfb : scan (.fork initial deck) 13 f_fhgfb 5 15675 57651 = true := by decide +kernel
theorem part_fhgfd : scan (.fork initial deck) 13 f_fhgfd 5 35675 57653 = true := by decide +kernel
theorem part_fhgff : scan (.fork initial deck) 13 f_fhgff 5 55675 57655 = true := by decide +kernel
theorem part_fhgfg : scan (.fork initial deck) 13 f_fhgfg 5 65675 57656 = true := by decide +kernel
theorem part_fhgf : scan (.fork initial deck) 14 f_fhgf 4 5675 5765 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhgfb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhgfd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhgff
  · apply takeCell
    · decide +kernel
    · exact part_fhgfg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhgg : scan (.fork initial deck) 14 f_fhgg 4 6675 5766 = true := by decide +kernel
theorem part_fhghf : scan (.fork initial deck) 13 f_fhghf 5 57675 57675 = true := by decide +kernel
theorem part_fhghg : scan (.fork initial deck) 13 f_fhghg 5 67675 57676 = true := by decide +kernel
theorem part_fhghk : scan (.fork initial deck) 13 f_fhghk 5 107675 57680 = true := by decide +kernel
theorem part_fhghl : scan (.fork initial deck) 13 f_fhghl 5 117675 57681 = true := by decide +kernel
theorem part_fhgh : scan (.fork initial deck) 14 f_fhgh 4 7675 5767 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhghf
  · apply takeCell
    · decide +kernel
    · exact part_fhghg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhghk
  · apply takeCell
    · decide +kernel
    · exact part_fhghl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhgi : scan (.fork initial deck) 14 f_fhgi 4 8675 5768 = true := by decide +kernel
theorem part_fhgj : scan (.fork initial deck) 14 f_fhgj 4 9675 5769 = true := by decide +kernel
theorem part_fhgm : scan (.fork initial deck) 14 f_fhgm 4 12675 5772 = true := by decide +kernel
theorem part_fhgn : scan (.fork initial deck) 14 f_fhgn 4 13675 5773 = true := by decide +kernel
theorem part_fhg : scan (.fork initial deck) 15 f_fhg 3 675 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhge
  · apply takeCell
    · decide +kernel
    · exact part_fhgf
  · apply takeCell
    · decide +kernel
    · exact part_fhgg
  · apply takeCell
    · decide +kernel
    · exact part_fhgh
  · apply takeCell
    · decide +kernel
    · exact part_fhgi
  · apply takeCell
    · decide +kernel
    · exact part_fhgj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhgm
  · apply takeCell
    · decide +kernel
    · exact part_fhgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhhf : scan (.fork initial deck) 14 f_fhhf 4 5775 5775 = true := by decide +kernel
theorem part_fhhg : scan (.fork initial deck) 14 f_fhhg 4 6775 5776 = true := by decide +kernel
theorem part_fhhh : scan (.fork initial deck) 14 f_fhhh 4 7775 5777 = true := by decide +kernel
theorem part_fhho : scan (.fork initial deck) 14 f_fhho 4 14775 5784 = true := by decide +kernel
theorem part_fhh : scan (.fork initial deck) 15 f_fhh 3 775 577 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhhf
  · apply takeCell
    · decide +kernel
    · exact part_fhhg
  · apply takeCell
    · decide +kernel
    · exact part_fhhh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhif : scan (.fork initial deck) 14 f_fhif 4 5875 5785 = true := by decide +kernel
theorem part_fhig : scan (.fork initial deck) 14 f_fhig 4 6875 5786 = true := by decide +kernel
theorem part_fhih : scan (.fork initial deck) 14 f_fhih 4 7875 5787 = true := by decide +kernel
theorem part_fhii : scan (.fork initial deck) 14 f_fhii 4 8875 5788 = true := by decide +kernel
theorem part_fhij : scan (.fork initial deck) 14 f_fhij 4 9875 5789 = true := by decide +kernel
theorem part_fhik : scan (.fork initial deck) 14 f_fhik 4 10875 5790 = true := by decide +kernel
theorem part_fhil : scan (.fork initial deck) 14 f_fhil 4 11875 5791 = true := by decide +kernel
theorem part_fhim : scan (.fork initial deck) 14 f_fhim 4 12875 5792 = true := by decide +kernel
theorem part_fhin : scan (.fork initial deck) 14 f_fhin 4 13875 5793 = true := by decide +kernel
theorem part_fhip : scan (.fork initial deck) 14 f_fhip 4 15875 5795 = true := by decide +kernel
theorem part_fhi : scan (.fork initial deck) 15 f_fhi 3 875 578 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhif
  · apply takeCell
    · decide +kernel
    · exact part_fhig
  · apply takeCell
    · decide +kernel
    · exact part_fhih
  · apply takeCell
    · decide +kernel
    · exact part_fhii
  · apply takeCell
    · decide +kernel
    · exact part_fhij
  · apply takeCell
    · decide +kernel
    · exact part_fhik
  · apply takeCell
    · decide +kernel
    · exact part_fhil
  · apply takeCell
    · decide +kernel
    · exact part_fhim
  · apply takeCell
    · decide +kernel
    · exact part_fhin
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhjg : scan (.fork initial deck) 14 f_fhjg 4 6975 5796 = true := by decide +kernel
theorem part_fhjh : scan (.fork initial deck) 14 f_fhjh 4 7975 5797 = true := by decide +kernel
theorem part_fhji : scan (.fork initial deck) 14 f_fhji 4 8975 5798 = true := by decide +kernel
theorem part_fhjj : scan (.fork initial deck) 14 f_fhjj 4 9975 5799 = true := by decide +kernel
theorem part_fhjk : scan (.fork initial deck) 14 f_fhjk 4 10975 5800 = true := by decide +kernel
theorem part_fhjl : scan (.fork initial deck) 14 f_fhjl 4 11975 5801 = true := by decide +kernel
theorem part_fhjm : scan (.fork initial deck) 14 f_fhjm 4 12975 5802 = true := by decide +kernel
theorem part_fhjn : scan (.fork initial deck) 14 f_fhjn 4 13975 5803 = true := by decide +kernel
theorem part_fhjo : scan (.fork initial deck) 14 f_fhjo 4 14975 5804 = true := by decide +kernel
theorem part_fhjpl : scan (.fork initial deck) 13 f_fhjpl 5 125975 58061 = true := by decide +kernel
theorem part_fhjpm : scan (.fork initial deck) 13 f_fhjpm 5 135975 58062 = true := by decide +kernel
theorem part_fhjp : scan (.fork initial deck) 14 f_fhjp 4 15975 5805 = true := by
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
    · exact part_fhjpl
  · apply takeCell
    · decide +kernel
    · exact part_fhjpm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fhjq : scan (.fork initial deck) 14 f_fhjq 4 16975 5806 = true := by decide +kernel
theorem part_fhj : scan (.fork initial deck) 15 f_fhj 3 975 579 = true := by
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
    · exact part_fhjg
  · apply takeCell
    · decide +kernel
    · exact part_fhjh
  · apply takeCell
    · decide +kernel
    · exact part_fhji
  · apply takeCell
    · decide +kernel
    · exact part_fhjj
  · apply takeCell
    · decide +kernel
    · exact part_fhjk
  · apply takeCell
    · decide +kernel
    · exact part_fhjl
  · apply takeCell
    · decide +kernel
    · exact part_fhjm
  · apply takeCell
    · decide +kernel
    · exact part_fhjn
  · apply takeCell
    · decide +kernel
    · exact part_fhjo
  · apply takeCell
    · decide +kernel
    · exact part_fhjp
  · apply takeCell
    · decide +kernel
    · exact part_fhjq
  · decide +kernel
  · decide +kernel

theorem part_fhki : scan (.fork initial deck) 14 f_fhki 4 9075 5808 = true := by decide +kernel
theorem part_fhkj : scan (.fork initial deck) 14 f_fhkj 4 10075 5809 = true := by decide +kernel
theorem part_fhkk : scan (.fork initial deck) 14 f_fhkk 4 11075 5810 = true := by decide +kernel
theorem part_fhkl : scan (.fork initial deck) 14 f_fhkl 4 12075 5811 = true := by decide +kernel
theorem part_fhkm : scan (.fork initial deck) 14 f_fhkm 4 13075 5812 = true := by decide +kernel
theorem part_fhkn : scan (.fork initial deck) 14 f_fhkn 4 14075 5813 = true := by decide +kernel
theorem part_fhkp : scan (.fork initial deck) 14 f_fhkp 4 16075 5815 = true := by decide +kernel
theorem part_fhkq : scan (.fork initial deck) 14 f_fhkq 4 17075 5816 = true := by decide +kernel
theorem part_fhkr : scan (.fork initial deck) 14 f_fhkr 4 18075 5817 = true := by decide +kernel
theorem part_fhk : scan (.fork initial deck) 15 f_fhk 3 1075 580 = true := by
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
    · exact part_fhki
  · apply takeCell
    · decide +kernel
    · exact part_fhkj
  · apply takeCell
    · decide +kernel
    · exact part_fhkk
  · apply takeCell
    · decide +kernel
    · exact part_fhkl
  · apply takeCell
    · decide +kernel
    · exact part_fhkm
  · apply takeCell
    · decide +kernel
    · exact part_fhkn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fhkp
  · apply takeCell
    · decide +kernel
    · exact part_fhkq
  · apply takeCell
    · decide +kernel
    · exact part_fhkr
  · decide +kernel

theorem part_fh : scan (.fork initial deck) 16 f_fh 2 75 57 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fha
  · apply takeCell
    · decide +kernel
    · exact part_fhb
  · apply takeCell
    · decide +kernel
    · exact part_fhc
  · apply takeCell
    · decide +kernel
    · exact part_fhd
  · apply takeCell
    · decide +kernel
    · exact part_fhe
  · apply takeCell
    · decide +kernel
    · exact part_fhf
  · apply takeCell
    · decide +kernel
    · exact part_fhg
  · apply takeCell
    · decide +kernel
    · exact part_fhh
  · apply takeCell
    · decide +kernel
    · exact part_fhi
  · apply takeCell
    · decide +kernel
    · exact part_fhj
  · apply takeCell
    · decide +kernel
    · exact part_fhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fia : scan (.fork initial deck) 15 f_fia 3 85 580 = true := by decide +kernel
theorem part_fib : scan (.fork initial deck) 15 f_fib 3 185 581 = true := by decide +kernel
theorem part_fic : scan (.fork initial deck) 15 f_fic 3 285 582 = true := by decide +kernel
theorem part_fidb : scan (.fork initial deck) 14 f_fidb 4 1385 5831 = true := by decide +kernel
theorem part_fidc : scan (.fork initial deck) 14 f_fidc 4 2385 5832 = true := by decide +kernel
theorem part_fidd : scan (.fork initial deck) 14 f_fidd 4 3385 5833 = true := by decide +kernel
theorem part_fide : scan (.fork initial deck) 14 f_fide 4 4385 5834 = true := by decide +kernel
theorem part_fidf : scan (.fork initial deck) 14 f_fidf 4 5385 5835 = true := by decide +kernel
theorem part_fid : scan (.fork initial deck) 15 f_fid 3 385 583 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fidb
  · apply takeCell
    · decide +kernel
    · exact part_fidc
  · apply takeCell
    · decide +kernel
    · exact part_fidd
  · apply takeCell
    · decide +kernel
    · exact part_fide
  · apply takeCell
    · decide +kernel
    · exact part_fidf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fie : scan (.fork initial deck) 15 f_fie 3 485 584 = true := by decide +kernel
theorem part_fif : scan (.fork initial deck) 15 f_fif 3 585 585 = true := by decide +kernel
theorem part_fig : scan (.fork initial deck) 15 f_fig 3 685 586 = true := by decide +kernel
theorem part_fihe : scan (.fork initial deck) 14 f_fihe 4 4785 5874 = true := by decide +kernel
theorem part_fihh : scan (.fork initial deck) 14 f_fihh 4 7785 5877 = true := by decide +kernel
theorem part_fihi : scan (.fork initial deck) 14 f_fihi 4 8785 5878 = true := by decide +kernel
theorem part_fihl : scan (.fork initial deck) 14 f_fihl 4 11785 5881 = true := by decide +kernel
theorem part_fihm : scan (.fork initial deck) 14 f_fihm 4 12785 5882 = true := by decide +kernel
theorem part_fih : scan (.fork initial deck) 15 f_fih 3 785 587 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fihe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fihh
  · apply takeCell
    · decide +kernel
    · exact part_fihi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fihl
  · apply takeCell
    · decide +kernel
    · exact part_fihm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fii : scan (.fork initial deck) 15 f_fii 3 885 588 = true := by decide +kernel
theorem part_fil : scan (.fork initial deck) 15 f_fil 3 1185 591 = true := by decide +kernel
theorem part_fim : scan (.fork initial deck) 15 f_fim 3 1285 592 = true := by decide +kernel
theorem part_fin : scan (.fork initial deck) 15 f_fin 3 1385 593 = true := by decide +kernel
theorem part_fi : scan (.fork initial deck) 16 f_fi 2 85 58 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fia
  · apply takeCell
    · decide +kernel
    · exact part_fib
  · apply takeCell
    · decide +kernel
    · exact part_fic
  · apply takeCell
    · decide +kernel
    · exact part_fid
  · apply takeCell
    · decide +kernel
    · exact part_fie
  · apply takeCell
    · decide +kernel
    · exact part_fif
  · apply takeCell
    · decide +kernel
    · exact part_fig
  · apply takeCell
    · decide +kernel
    · exact part_fih
  · apply takeCell
    · decide +kernel
    · exact part_fii
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fil
  · apply takeCell
    · decide +kernel
    · exact part_fim
  · apply takeCell
    · decide +kernel
    · exact part_fin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fja : scan (.fork initial deck) 15 f_fja 3 95 590 = true := by decide +kernel
theorem part_fjb : scan (.fork initial deck) 15 f_fjb 3 195 591 = true := by decide +kernel
theorem part_fjc : scan (.fork initial deck) 15 f_fjc 3 295 592 = true := by decide +kernel
theorem part_fjdb : scan (.fork initial deck) 14 f_fjdb 4 1395 5931 = true := by decide +kernel
theorem part_fjdc : scan (.fork initial deck) 14 f_fjdc 4 2395 5932 = true := by decide +kernel
theorem part_fjde : scan (.fork initial deck) 14 f_fjde 4 4395 5934 = true := by decide +kernel
theorem part_fjdf : scan (.fork initial deck) 14 f_fjdf 4 5395 5935 = true := by decide +kernel
theorem part_fjdg : scan (.fork initial deck) 14 f_fjdg 4 6395 5936 = true := by decide +kernel
theorem part_fjdj : scan (.fork initial deck) 14 f_fjdj 4 9395 5939 = true := by decide +kernel
theorem part_fjdk : scan (.fork initial deck) 14 f_fjdk 4 10395 5940 = true := by decide +kernel
theorem part_fjdl : scan (.fork initial deck) 14 f_fjdl 4 11395 5941 = true := by decide +kernel
theorem part_fjd : scan (.fork initial deck) 15 f_fjd 3 395 593 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjdb
  · apply takeCell
    · decide +kernel
    · exact part_fjdc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjde
  · apply takeCell
    · decide +kernel
    · exact part_fjdf
  · apply takeCell
    · decide +kernel
    · exact part_fjdg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjdj
  · apply takeCell
    · decide +kernel
    · exact part_fjdk
  · apply takeCell
    · decide +kernel
    · exact part_fjdl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fje : scan (.fork initial deck) 15 f_fje 3 495 594 = true := by decide +kernel
theorem part_fjfa : scan (.fork initial deck) 14 f_fjfa 4 595 5950 = true := by decide +kernel
theorem part_fjfb : scan (.fork initial deck) 14 f_fjfb 4 1595 5951 = true := by decide +kernel
theorem part_fjfc : scan (.fork initial deck) 14 f_fjfc 4 2595 5952 = true := by decide +kernel
theorem part_fjfe : scan (.fork initial deck) 14 f_fjfe 4 4595 5954 = true := by decide +kernel
theorem part_fjff : scan (.fork initial deck) 14 f_fjff 4 5595 5955 = true := by decide +kernel
theorem part_fjfg : scan (.fork initial deck) 14 f_fjfg 4 6595 5956 = true := by decide +kernel
theorem part_fjfj : scan (.fork initial deck) 14 f_fjfj 4 9595 5959 = true := by decide +kernel
theorem part_fjfk : scan (.fork initial deck) 14 f_fjfk 4 10595 5960 = true := by decide +kernel
theorem part_fjfl : scan (.fork initial deck) 14 f_fjfl 4 11595 5961 = true := by decide +kernel
theorem part_fjfo : scan (.fork initial deck) 14 f_fjfo 4 14595 5964 = true := by decide +kernel
theorem part_fjfs : scan (.fork initial deck) 14 f_fjfs 4 18595 5968 = true := by decide +kernel
theorem part_fjf : scan (.fork initial deck) 15 f_fjf 3 595 595 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fjfa
  · apply takeCell
    · decide +kernel
    · exact part_fjfb
  · apply takeCell
    · decide +kernel
    · exact part_fjfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjfe
  · apply takeCell
    · decide +kernel
    · exact part_fjff
  · apply takeCell
    · decide +kernel
    · exact part_fjfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjfj
  · apply takeCell
    · decide +kernel
    · exact part_fjfk
  · apply takeCell
    · decide +kernel
    · exact part_fjfl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjfs

theorem part_fjg : scan (.fork initial deck) 15 f_fjg 3 695 596 = true := by decide +kernel
theorem part_fjh : scan (.fork initial deck) 15 f_fjh 3 795 597 = true := by decide +kernel
theorem part_fji : scan (.fork initial deck) 15 f_fji 3 895 598 = true := by decide +kernel
theorem part_fjja : scan (.fork initial deck) 14 f_fjja 4 995 5990 = true := by decide +kernel
theorem part_fjjb : scan (.fork initial deck) 14 f_fjjb 4 1995 5991 = true := by decide +kernel
theorem part_fjjd : scan (.fork initial deck) 14 f_fjjd 4 3995 5993 = true := by decide +kernel
theorem part_fjje : scan (.fork initial deck) 14 f_fjje 4 4995 5994 = true := by decide +kernel
theorem part_fjjfa : scan (.fork initial deck) 13 f_fjjfa 5 5995 59950 = true := by decide +kernel
theorem part_fjjfi : scan (.fork initial deck) 13 f_fjjfi 5 85995 59958 = true := by decide +kernel
theorem part_fjjfj : scan (.fork initial deck) 13 f_fjjfj 5 95995 59959 = true := by decide +kernel
theorem part_fjjfk : scan (.fork initial deck) 13 f_fjjfk 5 105995 59960 = true := by decide +kernel
theorem part_fjjfn : scan (.fork initial deck) 13 f_fjjfn 5 135995 59963 = true := by decide +kernel
theorem part_fjjf : scan (.fork initial deck) 14 f_fjjf 4 5995 5995 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fjjfa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjjfi
  · apply takeCell
    · decide +kernel
    · exact part_fjjfj
  · apply takeCell
    · decide +kernel
    · exact part_fjjfk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjjfn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fjjg : scan (.fork initial deck) 14 f_fjjg 4 6995 5996 = true := by decide +kernel
theorem part_fjjh : scan (.fork initial deck) 14 f_fjjh 4 7995 5997 = true := by decide +kernel
theorem part_fjji : scan (.fork initial deck) 14 f_fjji 4 8995 5998 = true := by decide +kernel
theorem part_fjjj : scan (.fork initial deck) 14 f_fjjj 4 9995 5999 = true := by decide +kernel
theorem part_fjjk : scan (.fork initial deck) 14 f_fjjk 4 10995 6000 = true := by decide +kernel
theorem part_fjjo : scan (.fork initial deck) 14 f_fjjo 4 14995 6004 = true := by decide +kernel
theorem part_fjjp : scan (.fork initial deck) 14 f_fjjp 4 15995 6005 = true := by decide +kernel
theorem part_fjjs : scan (.fork initial deck) 14 f_fjjs 4 18995 6008 = true := by decide +kernel
theorem part_fjj : scan (.fork initial deck) 15 f_fjj 3 995 599 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fjja
  · apply takeCell
    · decide +kernel
    · exact part_fjjb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjjd
  · apply takeCell
    · decide +kernel
    · exact part_fjje
  · apply takeCell
    · decide +kernel
    · exact part_fjjf
  · apply takeCell
    · decide +kernel
    · exact part_fjjg
  · apply takeCell
    · decide +kernel
    · exact part_fjjh
  · apply takeCell
    · decide +kernel
    · exact part_fjji
  · apply takeCell
    · decide +kernel
    · exact part_fjjj
  · apply takeCell
    · decide +kernel
    · exact part_fjjk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjjo
  · apply takeCell
    · decide +kernel
    · exact part_fjjp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjjs

theorem part_fjkb : scan (.fork initial deck) 14 f_fjkb 4 2095 6001 = true := by decide +kernel
theorem part_fjkc : scan (.fork initial deck) 14 f_fjkc 4 3095 6002 = true := by decide +kernel
theorem part_fjkg : scan (.fork initial deck) 14 f_fjkg 4 7095 6006 = true := by decide +kernel
theorem part_fjkk : scan (.fork initial deck) 14 f_fjkk 4 11095 6010 = true := by decide +kernel
theorem part_fjko : scan (.fork initial deck) 14 f_fjko 4 15095 6014 = true := by decide +kernel
theorem part_fjkp : scan (.fork initial deck) 14 f_fjkp 4 16095 6015 = true := by decide +kernel
theorem part_fjks : scan (.fork initial deck) 14 f_fjks 4 19095 6018 = true := by decide +kernel
theorem part_fjk : scan (.fork initial deck) 15 f_fjk 3 1095 600 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjkb
  · apply takeCell
    · decide +kernel
    · exact part_fjkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjko
  · apply takeCell
    · decide +kernel
    · exact part_fjkp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjks

theorem part_fjlh : scan (.fork initial deck) 14 f_fjlh 4 8195 6017 = true := by decide +kernel
theorem part_fjli : scan (.fork initial deck) 14 f_fjli 4 9195 6018 = true := by decide +kernel
theorem part_fjlj : scan (.fork initial deck) 14 f_fjlj 4 10195 6019 = true := by decide +kernel
theorem part_fjlk : scan (.fork initial deck) 14 f_fjlk 4 11195 6020 = true := by decide +kernel
theorem part_fjlm : scan (.fork initial deck) 14 f_fjlm 4 13195 6022 = true := by decide +kernel
theorem part_fjlo : scan (.fork initial deck) 14 f_fjlo 4 15195 6024 = true := by decide +kernel
theorem part_fjl : scan (.fork initial deck) 15 f_fjl 3 1195 601 = true := by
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
    · exact part_fjlh
  · apply takeCell
    · decide +kernel
    · exact part_fjli
  · apply takeCell
    · decide +kernel
    · exact part_fjlj
  · apply takeCell
    · decide +kernel
    · exact part_fjlk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjlm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjlo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fjm : scan (.fork initial deck) 15 f_fjm 3 1295 602 = true := by decide +kernel
theorem part_fjn : scan (.fork initial deck) 15 f_fjn 3 1395 603 = true := by decide +kernel
theorem part_fjo : scan (.fork initial deck) 15 f_fjo 3 1495 604 = true := by decide +kernel
theorem part_fjp : scan (.fork initial deck) 15 f_fjp 3 1595 605 = true := by decide +kernel
theorem part_fjr : scan (.fork initial deck) 15 f_fjr 3 1795 607 = true := by decide +kernel
theorem part_fjs : scan (.fork initial deck) 15 f_fjs 3 1895 608 = true := by decide +kernel
theorem part_fj : scan (.fork initial deck) 16 f_fj 2 95 59 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fja
  · apply takeCell
    · decide +kernel
    · exact part_fjb
  · apply takeCell
    · decide +kernel
    · exact part_fjc
  · apply takeCell
    · decide +kernel
    · exact part_fjd
  · apply takeCell
    · decide +kernel
    · exact part_fje
  · apply takeCell
    · decide +kernel
    · exact part_fjf
  · apply takeCell
    · decide +kernel
    · exact part_fjg
  · apply takeCell
    · decide +kernel
    · exact part_fjh
  · apply takeCell
    · decide +kernel
    · exact part_fji
  · apply takeCell
    · decide +kernel
    · exact part_fjj
  · apply takeCell
    · decide +kernel
    · exact part_fjk
  · apply takeCell
    · decide +kernel
    · exact part_fjl
  · apply takeCell
    · decide +kernel
    · exact part_fjm
  · apply takeCell
    · decide +kernel
    · exact part_fjn
  · apply takeCell
    · decide +kernel
    · exact part_fjo
  · apply takeCell
    · decide +kernel
    · exact part_fjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fjr
  · apply takeCell
    · decide +kernel
    · exact part_fjs

theorem part_fkb : scan (.fork initial deck) 15 f_fkb 3 205 601 = true := by decide +kernel
theorem part_fkc : scan (.fork initial deck) 15 f_fkc 3 305 602 = true := by decide +kernel
theorem part_fkd : scan (.fork initial deck) 15 f_fkd 3 405 603 = true := by decide +kernel
theorem part_fke : scan (.fork initial deck) 15 f_fke 3 505 604 = true := by decide +kernel
theorem part_fkfa : scan (.fork initial deck) 14 f_fkfa 4 605 6050 = true := by decide +kernel
theorem part_fkfb : scan (.fork initial deck) 14 f_fkfb 4 1605 6051 = true := by decide +kernel
theorem part_fkfc : scan (.fork initial deck) 14 f_fkfc 4 2605 6052 = true := by decide +kernel
theorem part_fkfe : scan (.fork initial deck) 14 f_fkfe 4 4605 6054 = true := by decide +kernel
theorem part_fkff : scan (.fork initial deck) 14 f_fkff 4 5605 6055 = true := by decide +kernel
theorem part_fkfg : scan (.fork initial deck) 14 f_fkfg 4 6605 6056 = true := by decide +kernel
theorem part_fkfi : scan (.fork initial deck) 14 f_fkfi 4 8605 6058 = true := by decide +kernel
theorem part_fkf : scan (.fork initial deck) 15 f_fkf 3 605 605 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fkfa
  · apply takeCell
    · decide +kernel
    · exact part_fkfb
  · apply takeCell
    · decide +kernel
    · exact part_fkfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkfe
  · apply takeCell
    · decide +kernel
    · exact part_fkff
  · apply takeCell
    · decide +kernel
    · exact part_fkfg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkfi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fkgc : scan (.fork initial deck) 14 f_fkgc 4 2705 6062 = true := by decide +kernel
theorem part_fkge : scan (.fork initial deck) 14 f_fkge 4 4705 6064 = true := by decide +kernel
theorem part_fkgg : scan (.fork initial deck) 14 f_fkgg 4 6705 6066 = true := by decide +kernel
theorem part_fkgi : scan (.fork initial deck) 14 f_fkgi 4 8705 6068 = true := by decide +kernel
theorem part_fkgj : scan (.fork initial deck) 14 f_fkgj 4 9705 6069 = true := by decide +kernel
theorem part_fkgl : scan (.fork initial deck) 14 f_fkgl 4 11705 6071 = true := by decide +kernel
theorem part_fkg : scan (.fork initial deck) 15 f_fkg 3 705 606 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkgi
  · apply takeCell
    · decide +kernel
    · exact part_fkgj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkgl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fkh : scan (.fork initial deck) 15 f_fkh 3 805 607 = true := by decide +kernel
theorem part_fki : scan (.fork initial deck) 15 f_fki 3 905 608 = true := by decide +kernel
theorem part_fkj : scan (.fork initial deck) 15 f_fkj 3 1005 609 = true := by decide +kernel
theorem part_fkke : scan (.fork initial deck) 14 f_fkke 4 5105 6104 = true := by decide +kernel
theorem part_fkkf : scan (.fork initial deck) 14 f_fkkf 4 6105 6105 = true := by decide +kernel
theorem part_fkkk : scan (.fork initial deck) 14 f_fkkk 4 11105 6110 = true := by decide +kernel
theorem part_fkkm : scan (.fork initial deck) 14 f_fkkm 4 13105 6112 = true := by decide +kernel
theorem part_fkko : scan (.fork initial deck) 14 f_fkko 4 15105 6114 = true := by decide +kernel
theorem part_fkk : scan (.fork initial deck) 15 f_fkk 3 1105 610 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkke
  · apply takeCell
    · decide +kernel
    · exact part_fkkf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fkl : scan (.fork initial deck) 15 f_fkl 3 1205 611 = true := by decide +kernel
theorem part_fkm : scan (.fork initial deck) 15 f_fkm 3 1305 612 = true := by decide +kernel
theorem part_fkn : scan (.fork initial deck) 15 f_fkn 3 1405 613 = true := by decide +kernel
theorem part_fkq : scan (.fork initial deck) 15 f_fkq 3 1705 616 = true := by decide +kernel
theorem part_fk : scan (.fork initial deck) 16 f_fk 2 105 60 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkb
  · apply takeCell
    · decide +kernel
    · exact part_fkc
  · apply takeCell
    · decide +kernel
    · exact part_fkd
  · apply takeCell
    · decide +kernel
    · exact part_fke
  · apply takeCell
    · decide +kernel
    · exact part_fkf
  · apply takeCell
    · decide +kernel
    · exact part_fkg
  · apply takeCell
    · decide +kernel
    · exact part_fkh
  · apply takeCell
    · decide +kernel
    · exact part_fki
  · apply takeCell
    · decide +kernel
    · exact part_fkj
  · apply takeCell
    · decide +kernel
    · exact part_fkk
  · apply takeCell
    · decide +kernel
    · exact part_fkl
  · apply takeCell
    · decide +kernel
    · exact part_fkm
  · apply takeCell
    · decide +kernel
    · exact part_fkn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fkq
  · decide +kernel
  · decide +kernel

theorem part_fla : scan (.fork initial deck) 15 f_fla 3 115 610 = true := by decide +kernel
theorem part_fld : scan (.fork initial deck) 15 f_fld 3 415 613 = true := by decide +kernel
theorem part_flf : scan (.fork initial deck) 15 f_flf 3 615 615 = true := by decide +kernel
theorem part_flg : scan (.fork initial deck) 15 f_flg 3 715 616 = true := by decide +kernel
theorem part_flh : scan (.fork initial deck) 15 f_flh 3 815 617 = true := by decide +kernel
theorem part_flj : scan (.fork initial deck) 15 f_flj 3 1015 619 = true := by decide +kernel
theorem part_flk : scan (.fork initial deck) 15 f_flk 3 1115 620 = true := by decide +kernel
theorem part_fll : scan (.fork initial deck) 15 f_fll 3 1215 621 = true := by decide +kernel
theorem part_flm : scan (.fork initial deck) 15 f_flm 3 1315 622 = true := by decide +kernel
theorem part_fln : scan (.fork initial deck) 15 f_fln 3 1415 623 = true := by decide +kernel
theorem part_flo : scan (.fork initial deck) 15 f_flo 3 1515 624 = true := by decide +kernel
theorem part_flp : scan (.fork initial deck) 15 f_flp 3 1615 625 = true := by decide +kernel
theorem part_fl : scan (.fork initial deck) 16 f_fl 2 115 61 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fla
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fld
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_flf
  · apply takeCell
    · decide +kernel
    · exact part_flg
  · apply takeCell
    · decide +kernel
    · exact part_flh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_flj
  · apply takeCell
    · decide +kernel
    · exact part_flk
  · apply takeCell
    · decide +kernel
    · exact part_fll
  · apply takeCell
    · decide +kernel
    · exact part_flm
  · apply takeCell
    · decide +kernel
    · exact part_fln
  · apply takeCell
    · decide +kernel
    · exact part_flo
  · apply takeCell
    · decide +kernel
    · exact part_flp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fmc : scan (.fork initial deck) 15 f_fmc 3 325 622 = true := by decide +kernel
theorem part_fmg : scan (.fork initial deck) 15 f_fmg 3 725 626 = true := by decide +kernel
theorem part_fmh : scan (.fork initial deck) 15 f_fmh 3 825 627 = true := by decide +kernel
theorem part_fmi : scan (.fork initial deck) 15 f_fmi 3 925 628 = true := by decide +kernel
theorem part_fmj : scan (.fork initial deck) 15 f_fmj 3 1025 629 = true := by decide +kernel
theorem part_fmk : scan (.fork initial deck) 15 f_fmk 3 1125 630 = true := by decide +kernel
theorem part_fml : scan (.fork initial deck) 15 f_fml 3 1225 631 = true := by decide +kernel
theorem part_fmn : scan (.fork initial deck) 15 f_fmn 3 1425 633 = true := by decide +kernel
theorem part_fmo : scan (.fork initial deck) 15 f_fmo 3 1525 634 = true := by decide +kernel
theorem part_fmpj : scan (.fork initial deck) 14 f_fmpj 4 10625 6359 = true := by decide +kernel
theorem part_fmpo : scan (.fork initial deck) 14 f_fmpo 4 15625 6364 = true := by decide +kernel
theorem part_fmpp : scan (.fork initial deck) 14 f_fmpp 4 16625 6365 = true := by decide +kernel
theorem part_fmpq : scan (.fork initial deck) 14 f_fmpq 4 17625 6366 = true := by decide +kernel
theorem part_fmp : scan (.fork initial deck) 15 f_fmp 3 1625 635 = true := by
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
    · exact part_fmpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fmpo
  · apply takeCell
    · decide +kernel
    · exact part_fmpp
  · apply takeCell
    · decide +kernel
    · exact part_fmpq
  · decide +kernel
  · decide +kernel

theorem part_fmq : scan (.fork initial deck) 15 f_fmq 3 1725 636 = true := by decide +kernel
theorem part_fm : scan (.fork initial deck) 16 f_fm 2 125 62 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fmc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fmg
  · apply takeCell
    · decide +kernel
    · exact part_fmh
  · apply takeCell
    · decide +kernel
    · exact part_fmi
  · apply takeCell
    · decide +kernel
    · exact part_fmj
  · apply takeCell
    · decide +kernel
    · exact part_fmk
  · apply takeCell
    · decide +kernel
    · exact part_fml
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fmn
  · apply takeCell
    · decide +kernel
    · exact part_fmo
  · apply takeCell
    · decide +kernel
    · exact part_fmp
  · apply takeCell
    · decide +kernel
    · exact part_fmq
  · decide +kernel
  · decide +kernel

theorem part_fnh : scan (.fork initial deck) 15 f_fnh 3 835 637 = true := by decide +kernel
theorem part_fni : scan (.fork initial deck) 15 f_fni 3 935 638 = true := by decide +kernel
theorem part_fnj : scan (.fork initial deck) 15 f_fnj 3 1035 639 = true := by decide +kernel
theorem part_fnk : scan (.fork initial deck) 15 f_fnk 3 1135 640 = true := by decide +kernel
theorem part_fnm : scan (.fork initial deck) 15 f_fnm 3 1335 642 = true := by decide +kernel
theorem part_fnnf : scan (.fork initial deck) 14 f_fnnf 4 6435 6435 = true := by decide +kernel
theorem part_fnng : scan (.fork initial deck) 14 f_fnng 4 7435 6436 = true := by decide +kernel
theorem part_fnnj : scan (.fork initial deck) 14 f_fnnj 4 10435 6439 = true := by decide +kernel
theorem part_fnnn : scan (.fork initial deck) 14 f_fnnn 4 14435 6443 = true := by decide +kernel
theorem part_fnnr : scan (.fork initial deck) 14 f_fnnr 4 18435 6447 = true := by decide +kernel
theorem part_fnns : scan (.fork initial deck) 14 f_fnns 4 19435 6448 = true := by decide +kernel
theorem part_fnn : scan (.fork initial deck) 15 f_fnn 3 1435 643 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnnf
  · apply takeCell
    · decide +kernel
    · exact part_fnng
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnnr
  · apply takeCell
    · decide +kernel
    · exact part_fnns

theorem part_fno : scan (.fork initial deck) 15 f_fno 3 1535 644 = true := by decide +kernel
theorem part_fnp : scan (.fork initial deck) 15 f_fnp 3 1635 645 = true := by decide +kernel
theorem part_fnq : scan (.fork initial deck) 15 f_fnq 3 1735 646 = true := by decide +kernel
theorem part_fnrk : scan (.fork initial deck) 14 f_fnrk 4 11835 6480 = true := by decide +kernel
theorem part_fnrn : scan (.fork initial deck) 14 f_fnrn 4 14835 6483 = true := by decide +kernel
theorem part_fnro : scan (.fork initial deck) 14 f_fnro 4 15835 6484 = true := by decide +kernel
theorem part_fnrp : scan (.fork initial deck) 14 f_fnrp 4 16835 6485 = true := by decide +kernel
theorem part_fnrr : scan (.fork initial deck) 14 f_fnrr 4 18835 6487 = true := by decide +kernel
theorem part_fnrs : scan (.fork initial deck) 14 f_fnrs 4 19835 6488 = true := by decide +kernel
theorem part_fnr : scan (.fork initial deck) 15 f_fnr 3 1835 647 = true := by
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
    · exact part_fnrk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnrn
  · apply takeCell
    · decide +kernel
    · exact part_fnro
  · apply takeCell
    · decide +kernel
    · exact part_fnrp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnrr
  · apply takeCell
    · decide +kernel
    · exact part_fnrs

theorem part_fns : scan (.fork initial deck) 15 f_fns 3 1935 648 = true := by decide +kernel
theorem part_fn : scan (.fork initial deck) 16 f_fn 2 135 63 = true := by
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
    · exact part_fnh
  · apply takeCell
    · decide +kernel
    · exact part_fni
  · apply takeCell
    · decide +kernel
    · exact part_fnj
  · apply takeCell
    · decide +kernel
    · exact part_fnk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fnm
  · apply takeCell
    · decide +kernel
    · exact part_fnn
  · apply takeCell
    · decide +kernel
    · exact part_fno
  · apply takeCell
    · decide +kernel
    · exact part_fnp
  · apply takeCell
    · decide +kernel
    · exact part_fnq
  · apply takeCell
    · decide +kernel
    · exact part_fnr
  · apply takeCell
    · decide +kernel
    · exact part_fns

theorem part_fob : scan (.fork initial deck) 15 f_fob 3 245 641 = true := by decide +kernel
theorem part_focc : scan (.fork initial deck) 14 f_focc 4 2345 6422 = true := by decide +kernel
theorem part_focd : scan (.fork initial deck) 14 f_focd 4 3345 6423 = true := by decide +kernel
theorem part_foce : scan (.fork initial deck) 14 f_foce 4 4345 6424 = true := by decide +kernel
theorem part_focg : scan (.fork initial deck) 14 f_focg 4 6345 6426 = true := by decide +kernel
theorem part_foch : scan (.fork initial deck) 14 f_foch 4 7345 6427 = true := by decide +kernel
theorem part_foci : scan (.fork initial deck) 14 f_foci 4 8345 6428 = true := by decide +kernel
theorem part_focq : scan (.fork initial deck) 14 f_focq 4 16345 6436 = true := by decide +kernel
theorem part_foc : scan (.fork initial deck) 15 f_foc 3 345 642 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_focc
  · apply takeCell
    · decide +kernel
    · exact part_focd
  · apply takeCell
    · decide +kernel
    · exact part_foce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_focg
  · apply takeCell
    · decide +kernel
    · exact part_foch
  · apply takeCell
    · decide +kernel
    · exact part_foci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_focq
  · decide +kernel
  · decide +kernel

theorem part_fod : scan (.fork initial deck) 15 f_fod 3 445 643 = true := by decide +kernel
theorem part_fof : scan (.fork initial deck) 15 f_fof 3 645 645 = true := by decide +kernel
theorem part_fogc : scan (.fork initial deck) 14 f_fogc 4 2745 6462 = true := by decide +kernel
theorem part_fogd : scan (.fork initial deck) 14 f_fogd 4 3745 6463 = true := by decide +kernel
theorem part_foge : scan (.fork initial deck) 14 f_foge 4 4745 6464 = true := by decide +kernel
theorem part_fogg : scan (.fork initial deck) 14 f_fogg 4 6745 6466 = true := by decide +kernel
theorem part_fogh : scan (.fork initial deck) 14 f_fogh 4 7745 6467 = true := by decide +kernel
theorem part_fogl : scan (.fork initial deck) 14 f_fogl 4 11745 6471 = true := by decide +kernel
theorem part_fogm : scan (.fork initial deck) 14 f_fogm 4 12745 6472 = true := by decide +kernel
theorem part_fogo : scan (.fork initial deck) 14 f_fogo 4 14745 6474 = true := by decide +kernel
theorem part_fogp : scan (.fork initial deck) 14 f_fogp 4 15745 6475 = true := by decide +kernel
theorem part_fog : scan (.fork initial deck) 15 f_fog 3 745 646 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fogc
  · apply takeCell
    · decide +kernel
    · exact part_fogd
  · apply takeCell
    · decide +kernel
    · exact part_foge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fogg
  · apply takeCell
    · decide +kernel
    · exact part_fogh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fogl
  · apply takeCell
    · decide +kernel
    · exact part_fogm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fogo
  · apply takeCell
    · decide +kernel
    · exact part_fogp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_foh : scan (.fork initial deck) 15 f_foh 3 845 647 = true := by decide +kernel
theorem part_foi : scan (.fork initial deck) 15 f_foi 3 945 648 = true := by decide +kernel
theorem part_fojb : scan (.fork initial deck) 14 f_fojb 4 2045 6491 = true := by decide +kernel
theorem part_fojd : scan (.fork initial deck) 14 f_fojd 4 4045 6493 = true := by decide +kernel
theorem part_foje : scan (.fork initial deck) 14 f_foje 4 5045 6494 = true := by decide +kernel
theorem part_fojf : scan (.fork initial deck) 14 f_fojf 4 6045 6495 = true := by decide +kernel
theorem part_fojh : scan (.fork initial deck) 14 f_fojh 4 8045 6497 = true := by decide +kernel
theorem part_foji : scan (.fork initial deck) 14 f_foji 4 9045 6498 = true := by decide +kernel
theorem part_fojj : scan (.fork initial deck) 14 f_fojj 4 10045 6499 = true := by decide +kernel
theorem part_fojm : scan (.fork initial deck) 14 f_fojm 4 13045 6502 = true := by decide +kernel
theorem part_foj : scan (.fork initial deck) 15 f_foj 3 1045 649 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fojb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fojd
  · apply takeCell
    · decide +kernel
    · exact part_foje
  · apply takeCell
    · decide +kernel
    · exact part_fojf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fojh
  · apply takeCell
    · decide +kernel
    · exact part_foji
  · apply takeCell
    · decide +kernel
    · exact part_fojj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fojm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fokb : scan (.fork initial deck) 14 f_fokb 4 2145 6501 = true := by decide +kernel
theorem part_fokc : scan (.fork initial deck) 14 f_fokc 4 3145 6502 = true := by decide +kernel
theorem part_foke : scan (.fork initial deck) 14 f_foke 4 5145 6504 = true := by decide +kernel
theorem part_fokf : scan (.fork initial deck) 14 f_fokf 4 6145 6505 = true := by decide +kernel
theorem part_fokg : scan (.fork initial deck) 14 f_fokg 4 7145 6506 = true := by decide +kernel
theorem part_foki : scan (.fork initial deck) 14 f_foki 4 9145 6508 = true := by decide +kernel
theorem part_fok : scan (.fork initial deck) 15 f_fok 3 1145 650 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fokb
  · apply takeCell
    · decide +kernel
    · exact part_fokc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foke
  · apply takeCell
    · decide +kernel
    · exact part_fokf
  · apply takeCell
    · decide +kernel
    · exact part_fokg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foki
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_folb : scan (.fork initial deck) 14 f_folb 4 2245 6511 = true := by decide +kernel
theorem part_folc : scan (.fork initial deck) 14 f_folc 4 3245 6512 = true := by decide +kernel
theorem part_fold : scan (.fork initial deck) 14 f_fold 4 4245 6513 = true := by decide +kernel
theorem part_fole : scan (.fork initial deck) 14 f_fole 4 5245 6514 = true := by decide +kernel
theorem part_folf : scan (.fork initial deck) 14 f_folf 4 6245 6515 = true := by decide +kernel
theorem part_folh : scan (.fork initial deck) 14 f_folh 4 8245 6517 = true := by decide +kernel
theorem part_foll : scan (.fork initial deck) 14 f_foll 4 12245 6521 = true := by decide +kernel
theorem part_folm : scan (.fork initial deck) 14 f_folm 4 13245 6522 = true := by decide +kernel
theorem part_foln : scan (.fork initial deck) 14 f_foln 4 14245 6523 = true := by decide +kernel
theorem part_folr : scan (.fork initial deck) 14 f_folr 4 18245 6527 = true := by decide +kernel
theorem part_fol : scan (.fork initial deck) 15 f_fol 3 1245 651 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_folb
  · apply takeCell
    · decide +kernel
    · exact part_folc
  · apply takeCell
    · decide +kernel
    · exact part_fold
  · apply takeCell
    · decide +kernel
    · exact part_fole
  · apply takeCell
    · decide +kernel
    · exact part_folf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_folh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foll
  · apply takeCell
    · decide +kernel
    · exact part_folm
  · apply takeCell
    · decide +kernel
    · exact part_foln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_folr
  · decide +kernel

theorem part_fom : scan (.fork initial deck) 15 f_fom 3 1345 652 = true := by decide +kernel
theorem part_fon : scan (.fork initial deck) 15 f_fon 3 1445 653 = true := by decide +kernel
theorem part_fooe : scan (.fork initial deck) 14 f_fooe 4 5545 6544 = true := by decide +kernel
theorem part_foof : scan (.fork initial deck) 14 f_foof 4 6545 6545 = true := by decide +kernel
theorem part_foog : scan (.fork initial deck) 14 f_foog 4 7545 6546 = true := by decide +kernel
theorem part_fooh : scan (.fork initial deck) 14 f_fooh 4 8545 6547 = true := by decide +kernel
theorem part_fooi : scan (.fork initial deck) 14 f_fooi 4 9545 6548 = true := by decide +kernel
theorem part_fooj : scan (.fork initial deck) 14 f_fooj 4 10545 6549 = true := by decide +kernel
theorem part_fool : scan (.fork initial deck) 14 f_fool 4 12545 6551 = true := by decide +kernel
theorem part_foom : scan (.fork initial deck) 14 f_foom 4 13545 6552 = true := by decide +kernel
theorem part_fooo : scan (.fork initial deck) 14 f_fooo 4 15545 6554 = true := by decide +kernel
theorem part_fooq : scan (.fork initial deck) 14 f_fooq 4 17545 6556 = true := by decide +kernel
theorem part_foo : scan (.fork initial deck) 15 f_foo 3 1545 654 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fooe
  · apply takeCell
    · decide +kernel
    · exact part_foof
  · apply takeCell
    · decide +kernel
    · exact part_foog
  · apply takeCell
    · decide +kernel
    · exact part_fooh
  · apply takeCell
    · decide +kernel
    · exact part_fooi
  · apply takeCell
    · decide +kernel
    · exact part_fooj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fool
  · apply takeCell
    · decide +kernel
    · exact part_foom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fooo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fooq
  · decide +kernel
  · decide +kernel

theorem part_fope : scan (.fork initial deck) 14 f_fope 4 5645 6554 = true := by decide +kernel
theorem part_foph : scan (.fork initial deck) 14 f_foph 4 8645 6557 = true := by decide +kernel
theorem part_fopj : scan (.fork initial deck) 14 f_fopj 4 10645 6559 = true := by decide +kernel
theorem part_fopk : scan (.fork initial deck) 14 f_fopk 4 11645 6560 = true := by decide +kernel
theorem part_fopl : scan (.fork initial deck) 14 f_fopl 4 12645 6561 = true := by decide +kernel
theorem part_fopm : scan (.fork initial deck) 14 f_fopm 4 13645 6562 = true := by decide +kernel
theorem part_fopn : scan (.fork initial deck) 14 f_fopn 4 14645 6563 = true := by decide +kernel
theorem part_fopo : scan (.fork initial deck) 14 f_fopo 4 15645 6564 = true := by decide +kernel
theorem part_fopp : scan (.fork initial deck) 14 f_fopp 4 16645 6565 = true := by decide +kernel
theorem part_fopr : scan (.fork initial deck) 14 f_fopr 4 18645 6567 = true := by decide +kernel
theorem part_fop : scan (.fork initial deck) 15 f_fop 3 1645 655 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fope
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fopj
  · apply takeCell
    · decide +kernel
    · exact part_fopk
  · apply takeCell
    · decide +kernel
    · exact part_fopl
  · apply takeCell
    · decide +kernel
    · exact part_fopm
  · apply takeCell
    · decide +kernel
    · exact part_fopn
  · apply takeCell
    · decide +kernel
    · exact part_fopo
  · apply takeCell
    · decide +kernel
    · exact part_fopp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fopr
  · decide +kernel

theorem part_foqa : scan (.fork initial deck) 14 f_foqa 4 1745 6560 = true := by decide +kernel
theorem part_foqb : scan (.fork initial deck) 14 f_foqb 4 2745 6561 = true := by decide +kernel
theorem part_foqf : scan (.fork initial deck) 14 f_foqf 4 6745 6565 = true := by decide +kernel
theorem part_foqi : scan (.fork initial deck) 14 f_foqi 4 9745 6568 = true := by decide +kernel
theorem part_foqj : scan (.fork initial deck) 14 f_foqj 4 10745 6569 = true := by decide +kernel
theorem part_foqk : scan (.fork initial deck) 14 f_foqk 4 11745 6570 = true := by decide +kernel
theorem part_foqo : scan (.fork initial deck) 14 f_foqo 4 15745 6574 = true := by decide +kernel
theorem part_foqq : scan (.fork initial deck) 14 f_foqq 4 17745 6576 = true := by decide +kernel
theorem part_foq : scan (.fork initial deck) 15 f_foq 3 1745 656 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_foqa
  · apply takeCell
    · decide +kernel
    · exact part_foqb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foqf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foqi
  · apply takeCell
    · decide +kernel
    · exact part_foqj
  · apply takeCell
    · decide +kernel
    · exact part_foqk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_foqq
  · decide +kernel
  · decide +kernel

theorem part_for : scan (.fork initial deck) 15 f_for 3 1845 657 = true := by decide +kernel
theorem part_fos : scan (.fork initial deck) 15 f_fos 3 1945 658 = true := by decide +kernel
theorem part_fo : scan (.fork initial deck) 16 f_fo 2 145 64 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fob
  · apply takeCell
    · decide +kernel
    · exact part_foc
  · apply takeCell
    · decide +kernel
    · exact part_fod
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fof
  · apply takeCell
    · decide +kernel
    · exact part_fog
  · apply takeCell
    · decide +kernel
    · exact part_foh
  · apply takeCell
    · decide +kernel
    · exact part_foi
  · apply takeCell
    · decide +kernel
    · exact part_foj
  · apply takeCell
    · decide +kernel
    · exact part_fok
  · apply takeCell
    · decide +kernel
    · exact part_fol
  · apply takeCell
    · decide +kernel
    · exact part_fom
  · apply takeCell
    · decide +kernel
    · exact part_fon
  · apply takeCell
    · decide +kernel
    · exact part_foo
  · apply takeCell
    · decide +kernel
    · exact part_fop
  · apply takeCell
    · decide +kernel
    · exact part_foq
  · apply takeCell
    · decide +kernel
    · exact part_for
  · apply takeCell
    · decide +kernel
    · exact part_fos

theorem part_fpa : scan (.fork initial deck) 15 f_fpa 3 155 650 = true := by decide +kernel
theorem part_fpc : scan (.fork initial deck) 15 f_fpc 3 355 652 = true := by decide +kernel
theorem part_fpd : scan (.fork initial deck) 15 f_fpd 3 455 653 = true := by decide +kernel
theorem part_fpe : scan (.fork initial deck) 15 f_fpe 3 555 654 = true := by decide +kernel
theorem part_fpi : scan (.fork initial deck) 15 f_fpi 3 955 658 = true := by decide +kernel
theorem part_fpj : scan (.fork initial deck) 15 f_fpj 3 1055 659 = true := by decide +kernel
theorem part_fp : scan (.fork initial deck) 16 f_fp 2 155 65 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fpa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fpc
  · apply takeCell
    · decide +kernel
    · exact part_fpd
  · apply takeCell
    · decide +kernel
    · exact part_fpe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_fpi
  · apply takeCell
    · decide +kernel
    · exact part_fpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_fq : scan (.fork initial deck) 16 f_fq 2 165 66 = true := by decide +kernel
theorem part_frn : scan (.fork initial deck) 15 f_frn 3 1475 683 = true := by decide +kernel
theorem part_fro : scan (.fork initial deck) 15 f_fro 3 1575 684 = true := by decide +kernel
theorem part_frrf : scan (.fork initial deck) 14 f_frrf 4 6875 6875 = true := by decide +kernel
theorem part_frrg : scan (.fork initial deck) 14 f_frrg 4 7875 6876 = true := by decide +kernel
theorem part_frrj : scan (.fork initial deck) 14 f_frrj 4 10875 6879 = true := by decide +kernel
theorem part_frrk : scan (.fork initial deck) 14 f_frrk 4 11875 6880 = true := by decide +kernel
theorem part_frrl : scan (.fork initial deck) 14 f_frrl 4 12875 6881 = true := by decide +kernel
theorem part_frrn : scan (.fork initial deck) 14 f_frrn 4 14875 6883 = true := by decide +kernel
theorem part_frro : scan (.fork initial deck) 14 f_frro 4 15875 6884 = true := by decide +kernel
theorem part_frrp : scan (.fork initial deck) 14 f_frrp 4 16875 6885 = true := by decide +kernel
theorem part_frrs : scan (.fork initial deck) 14 f_frrs 4 19875 6888 = true := by decide +kernel
theorem part_frr : scan (.fork initial deck) 15 f_frr 3 1875 687 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frrf
  · apply takeCell
    · decide +kernel
    · exact part_frrg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frrj
  · apply takeCell
    · decide +kernel
    · exact part_frrk
  · apply takeCell
    · decide +kernel
    · exact part_frrl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frrn
  · apply takeCell
    · decide +kernel
    · exact part_frro
  · apply takeCell
    · decide +kernel
    · exact part_frrp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frrs

theorem part_frsc : scan (.fork initial deck) 14 f_frsc 4 3975 6882 = true := by decide +kernel
theorem part_frsg : scan (.fork initial deck) 14 f_frsg 4 7975 6886 = true := by decide +kernel
theorem part_frsh : scan (.fork initial deck) 14 f_frsh 4 8975 6887 = true := by decide +kernel
theorem part_frsi : scan (.fork initial deck) 14 f_frsi 4 9975 6888 = true := by decide +kernel
theorem part_frsk : scan (.fork initial deck) 14 f_frsk 4 11975 6890 = true := by decide +kernel
theorem part_frsm : scan (.fork initial deck) 14 f_frsm 4 13975 6892 = true := by decide +kernel
theorem part_frso : scan (.fork initial deck) 14 f_frso 4 15975 6894 = true := by decide +kernel
theorem part_frsp : scan (.fork initial deck) 14 f_frsp 4 16975 6895 = true := by decide +kernel
theorem part_frsq : scan (.fork initial deck) 14 f_frsq 4 17975 6896 = true := by decide +kernel
theorem part_frs : scan (.fork initial deck) 15 f_frs 3 1975 688 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frsc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frsg
  · apply takeCell
    · decide +kernel
    · exact part_frsh
  · apply takeCell
    · decide +kernel
    · exact part_frsi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frso
  · apply takeCell
    · decide +kernel
    · exact part_frsp
  · apply takeCell
    · decide +kernel
    · exact part_frsq
  · decide +kernel
  · decide +kernel

theorem part_fr : scan (.fork initial deck) 16 f_fr 2 175 67 = true := by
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
    · exact part_frn
  · apply takeCell
    · decide +kernel
    · exact part_fro
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_frr
  · apply takeCell
    · decide +kernel
    · exact part_frs

theorem part_f : scan (.fork initial deck) 17 f_f 1 5 5 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_fa
  · apply takeCell
    · decide +kernel
    · exact part_fb
  · apply takeCell
    · decide +kernel
    · exact part_fc
  · apply takeCell
    · decide +kernel
    · exact part_fd
  · apply takeCell
    · decide +kernel
    · exact part_fe
  · apply takeCell
    · decide +kernel
    · exact part_ff
  · apply takeCell
    · decide +kernel
    · exact part_fg
  · apply takeCell
    · decide +kernel
    · exact part_fh
  · apply takeCell
    · decide +kernel
    · exact part_fi
  · apply takeCell
    · decide +kernel
    · exact part_fj
  · apply takeCell
    · decide +kernel
    · exact part_fk
  · apply takeCell
    · decide +kernel
    · exact part_fl
  · apply takeCell
    · decide +kernel
    · exact part_fm
  · apply takeCell
    · decide +kernel
    · exact part_fn
  · apply takeCell
    · decide +kernel
    · exact part_fo
  · apply takeCell
    · decide +kernel
    · exact part_fp
  · apply takeCell
    · decide +kernel
    · exact part_fq
  · apply takeCell
    · decide +kernel
    · exact part_fr
  · decide +kernel

end FourPhase.Prefix.Exacts
