import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_haa : scan (.fork initial deck) 15 f_haa 3 7 700 = true := by decide +kernel
theorem part_hac : scan (.fork initial deck) 15 f_hac 3 207 702 = true := by decide +kernel
theorem part_haf : scan (.fork initial deck) 15 f_haf 3 507 705 = true := by decide +kernel
theorem part_hag : scan (.fork initial deck) 15 f_hag 3 607 706 = true := by decide +kernel
theorem part_hah : scan (.fork initial deck) 15 f_hah 3 707 707 = true := by decide +kernel
theorem part_haj : scan (.fork initial deck) 15 f_haj 3 907 709 = true := by decide +kernel
theorem part_hao : scan (.fork initial deck) 15 f_hao 3 1407 714 = true := by decide +kernel
theorem part_hapa : scan (.fork initial deck) 14 f_hapa 4 1507 7150 = true := by decide +kernel
theorem part_hapg : scan (.fork initial deck) 14 f_hapg 4 7507 7156 = true := by decide +kernel
theorem part_haph : scan (.fork initial deck) 14 f_haph 4 8507 7157 = true := by decide +kernel
theorem part_hapj : scan (.fork initial deck) 14 f_hapj 4 10507 7159 = true := by decide +kernel
theorem part_happ : scan (.fork initial deck) 14 f_happ 4 16507 7165 = true := by decide +kernel
theorem part_hap : scan (.fork initial deck) 15 f_hap 3 1507 715 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hapa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hapg
  · apply takeCell
    · decide +kernel
    · exact part_haph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hapj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_happ
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hare : scan (.fork initial deck) 14 f_hare 4 5707 7174 = true := by decide +kernel
theorem part_harf : scan (.fork initial deck) 14 f_harf 4 6707 7175 = true := by decide +kernel
theorem part_harg : scan (.fork initial deck) 14 f_harg 4 7707 7176 = true := by decide +kernel
theorem part_hari : scan (.fork initial deck) 14 f_hari 4 9707 7178 = true := by decide +kernel
theorem part_harj : scan (.fork initial deck) 14 f_harj 4 10707 7179 = true := by decide +kernel
theorem part_haro : scan (.fork initial deck) 14 f_haro 4 15707 7184 = true := by decide +kernel
theorem part_harp : scan (.fork initial deck) 14 f_harp 4 16707 7185 = true := by decide +kernel
theorem part_hars : scan (.fork initial deck) 14 f_hars 4 19707 7188 = true := by decide +kernel
theorem part_har : scan (.fork initial deck) 15 f_har 3 1707 717 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hare
  · apply takeCell
    · decide +kernel
    · exact part_harf
  · apply takeCell
    · decide +kernel
    · exact part_harg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hari
  · apply takeCell
    · decide +kernel
    · exact part_harj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_haro
  · apply takeCell
    · decide +kernel
    · exact part_harp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hars

theorem part_hasb : scan (.fork initial deck) 14 f_hasb 4 2807 7181 = true := by decide +kernel
theorem part_hasj : scan (.fork initial deck) 14 f_hasj 4 10807 7189 = true := by decide +kernel
theorem part_has : scan (.fork initial deck) 15 f_has 3 1807 718 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hasb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hasj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ha : scan (.fork initial deck) 16 f_ha 2 7 70 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_haa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hac
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_haf
  · apply takeCell
    · decide +kernel
    · exact part_hag
  · apply takeCell
    · decide +kernel
    · exact part_hah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_haj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hao
  · apply takeCell
    · decide +kernel
    · exact part_hap
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_har
  · apply takeCell
    · decide +kernel
    · exact part_has

theorem part_hba : scan (.fork initial deck) 15 f_hba 3 17 710 = true := by decide +kernel
theorem part_hbbg : scan (.fork initial deck) 14 f_hbbg 4 6117 7116 = true := by decide +kernel
theorem part_hbbh : scan (.fork initial deck) 14 f_hbbh 4 7117 7117 = true := by decide +kernel
theorem part_hbbj : scan (.fork initial deck) 14 f_hbbj 4 9117 7119 = true := by decide +kernel
theorem part_hbbl : scan (.fork initial deck) 14 f_hbbl 4 11117 7121 = true := by decide +kernel
theorem part_hbbm : scan (.fork initial deck) 14 f_hbbm 4 12117 7122 = true := by decide +kernel
theorem part_hbbn : scan (.fork initial deck) 14 f_hbbn 4 13117 7123 = true := by decide +kernel
theorem part_hbbp : scan (.fork initial deck) 14 f_hbbp 4 15117 7125 = true := by decide +kernel
theorem part_hbb : scan (.fork initial deck) 15 f_hbb 3 117 711 = true := by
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
    · exact part_hbbg
  · apply takeCell
    · decide +kernel
    · exact part_hbbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbbj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbbl
  · apply takeCell
    · decide +kernel
    · exact part_hbbm
  · apply takeCell
    · decide +kernel
    · exact part_hbbn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbbp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbca : scan (.fork initial deck) 14 f_hbca 4 217 7120 = true := by decide +kernel
theorem part_hbcb : scan (.fork initial deck) 14 f_hbcb 4 1217 7121 = true := by decide +kernel
theorem part_hbcca : scan (.fork initial deck) 13 f_hbcca 5 2217 71220 = true := by decide +kernel
theorem part_hbccb : scan (.fork initial deck) 13 f_hbccb 5 12217 71221 = true := by decide +kernel
theorem part_hbccc : scan (.fork initial deck) 13 f_hbccc 5 22217 71222 = true := by decide +kernel
theorem part_hbccg : scan (.fork initial deck) 13 f_hbccg 5 62217 71226 = true := by decide +kernel
theorem part_hbcck : scan (.fork initial deck) 13 f_hbcck 5 102217 71230 = true := by decide +kernel
theorem part_hbccl : scan (.fork initial deck) 13 f_hbccl 5 112217 71231 = true := by decide +kernel
theorem part_hbccm : scan (.fork initial deck) 13 f_hbccm 5 122217 71232 = true := by decide +kernel
theorem part_hbccp : scan (.fork initial deck) 13 f_hbccp 5 152217 71235 = true := by decide +kernel
theorem part_hbcc : scan (.fork initial deck) 14 f_hbcc 4 2217 7122 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hbcca
  · apply takeCell
    · decide +kernel
    · exact part_hbccb
  · apply takeCell
    · decide +kernel
    · exact part_hbccc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbccg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbcck
  · apply takeCell
    · decide +kernel
    · exact part_hbccl
  · apply takeCell
    · decide +kernel
    · exact part_hbccm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbccp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbcd : scan (.fork initial deck) 14 f_hbcd 4 3217 7123 = true := by decide +kernel
theorem part_hbceb : scan (.fork initial deck) 13 f_hbceb 5 14217 71241 = true := by decide +kernel
theorem part_hbcec : scan (.fork initial deck) 13 f_hbcec 5 24217 71242 = true := by decide +kernel
theorem part_hbced : scan (.fork initial deck) 13 f_hbced 5 34217 71243 = true := by decide +kernel
theorem part_hbcee : scan (.fork initial deck) 13 f_hbcee 5 44217 71244 = true := by decide +kernel
theorem part_hbcef : scan (.fork initial deck) 13 f_hbcef 5 54217 71245 = true := by decide +kernel
theorem part_hbcei : scan (.fork initial deck) 13 f_hbcei 5 84217 71248 = true := by decide +kernel
theorem part_hbceo : scan (.fork initial deck) 13 f_hbceo 5 144217 71254 = true := by decide +kernel
theorem part_hbce : scan (.fork initial deck) 14 f_hbce 4 4217 7124 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbceb
  · apply takeCell
    · decide +kernel
    · exact part_hbcec
  · apply takeCell
    · decide +kernel
    · exact part_hbced
  · apply takeCell
    · decide +kernel
    · exact part_hbcee
  · apply takeCell
    · decide +kernel
    · exact part_hbcef
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbcei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbceo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbcgb : scan (.fork initial deck) 13 f_hbcgb 5 16217 71261 = true := by decide +kernel
theorem part_hbcge : scan (.fork initial deck) 13 f_hbcge 5 46217 71264 = true := by decide +kernel
theorem part_hbcgf : scan (.fork initial deck) 13 f_hbcgf 5 56217 71265 = true := by decide +kernel
theorem part_hbcgg : scan (.fork initial deck) 13 f_hbcgg 5 66217 71266 = true := by decide +kernel
theorem part_hbcgi : scan (.fork initial deck) 13 f_hbcgi 5 86217 71268 = true := by decide +kernel
theorem part_hbcg : scan (.fork initial deck) 14 f_hbcg 4 6217 7126 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbcgb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbcge
  · apply takeCell
    · decide +kernel
    · exact part_hbcgf
  · apply takeCell
    · decide +kernel
    · exact part_hbcgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbcgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbch : scan (.fork initial deck) 14 f_hbch 4 7217 7127 = true := by decide +kernel
theorem part_hbc : scan (.fork initial deck) 15 f_hbc 3 217 712 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hbca
  · apply takeCell
    · decide +kernel
    · exact part_hbcb
  · apply takeCell
    · decide +kernel
    · exact part_hbcc
  · apply takeCell
    · decide +kernel
    · exact part_hbcd
  · apply takeCell
    · decide +kernel
    · exact part_hbce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbcg
  · apply takeCell
    · decide +kernel
    · exact part_hbch
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbdi : scan (.fork initial deck) 14 f_hbdi 4 8317 7138 = true := by decide +kernel
theorem part_hbdja : scan (.fork initial deck) 13 f_hbdja 5 9317 71390 = true := by decide +kernel
theorem part_hbdjc : scan (.fork initial deck) 13 f_hbdjc 5 29317 71392 = true := by decide +kernel
theorem part_hbdje : scan (.fork initial deck) 13 f_hbdje 5 49317 71394 = true := by decide +kernel
theorem part_hbdj : scan (.fork initial deck) 14 f_hbdj 4 9317 7139 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hbdja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbdjc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbdje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbdk : scan (.fork initial deck) 14 f_hbdk 4 10317 7140 = true := by decide +kernel
theorem part_hbdp : scan (.fork initial deck) 14 f_hbdp 4 15317 7145 = true := by decide +kernel
theorem part_hbdq : scan (.fork initial deck) 14 f_hbdq 4 16317 7146 = true := by decide +kernel
theorem part_hbdr : scan (.fork initial deck) 14 f_hbdr 4 17317 7147 = true := by decide +kernel
theorem part_hbds : scan (.fork initial deck) 14 f_hbds 4 18317 7148 = true := by decide +kernel
theorem part_hbd : scan (.fork initial deck) 15 f_hbd 3 317 713 = true := by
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
    · exact part_hbdi
  · apply takeCell
    · decide +kernel
    · exact part_hbdj
  · apply takeCell
    · decide +kernel
    · exact part_hbdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbdp
  · apply takeCell
    · decide +kernel
    · exact part_hbdq
  · apply takeCell
    · decide +kernel
    · exact part_hbdr
  · apply takeCell
    · decide +kernel
    · exact part_hbds

theorem part_hbec : scan (.fork initial deck) 14 f_hbec 4 2417 7142 = true := by decide +kernel
theorem part_hbed : scan (.fork initial deck) 14 f_hbed 4 3417 7143 = true := by decide +kernel
theorem part_hbee : scan (.fork initial deck) 14 f_hbee 4 4417 7144 = true := by decide +kernel
theorem part_hbef : scan (.fork initial deck) 14 f_hbef 4 5417 7145 = true := by decide +kernel
theorem part_hbeg : scan (.fork initial deck) 14 f_hbeg 4 6417 7146 = true := by decide +kernel
theorem part_hbei : scan (.fork initial deck) 14 f_hbei 4 8417 7148 = true := by decide +kernel
theorem part_hbe : scan (.fork initial deck) 15 f_hbe 3 417 714 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbec
  · apply takeCell
    · decide +kernel
    · exact part_hbed
  · apply takeCell
    · decide +kernel
    · exact part_hbee
  · apply takeCell
    · decide +kernel
    · exact part_hbef
  · apply takeCell
    · decide +kernel
    · exact part_hbeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbfj : scan (.fork initial deck) 14 f_hbfj 4 9517 7159 = true := by decide +kernel
theorem part_hbfn : scan (.fork initial deck) 14 f_hbfn 4 13517 7163 = true := by decide +kernel
theorem part_hbfp : scan (.fork initial deck) 14 f_hbfp 4 15517 7165 = true := by decide +kernel
theorem part_hbfr : scan (.fork initial deck) 14 f_hbfr 4 17517 7167 = true := by decide +kernel
theorem part_hbfs : scan (.fork initial deck) 14 f_hbfs 4 18517 7168 = true := by decide +kernel
theorem part_hbf : scan (.fork initial deck) 15 f_hbf 3 517 715 = true := by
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
    · exact part_hbfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbfn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbfp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbfr
  · apply takeCell
    · decide +kernel
    · exact part_hbfs

theorem part_hbga : scan (.fork initial deck) 14 f_hbga 4 617 7160 = true := by decide +kernel
theorem part_hbgb : scan (.fork initial deck) 14 f_hbgb 4 1617 7161 = true := by decide +kernel
theorem part_hbgc : scan (.fork initial deck) 14 f_hbgc 4 2617 7162 = true := by decide +kernel
theorem part_hbge : scan (.fork initial deck) 14 f_hbge 4 4617 7164 = true := by decide +kernel
theorem part_hbgf : scan (.fork initial deck) 14 f_hbgf 4 5617 7165 = true := by decide +kernel
theorem part_hbgg : scan (.fork initial deck) 14 f_hbgg 4 6617 7166 = true := by decide +kernel
theorem part_hbgi : scan (.fork initial deck) 14 f_hbgi 4 8617 7168 = true := by decide +kernel
theorem part_hbgkj : scan (.fork initial deck) 13 f_hbgkj 5 100617 71709 = true := by decide +kernel
theorem part_hbgkp : scan (.fork initial deck) 13 f_hbgkp 5 160617 71715 = true := by decide +kernel
theorem part_hbgkq : scan (.fork initial deck) 13 f_hbgkq 5 170617 71716 = true := by decide +kernel
theorem part_hbgk : scan (.fork initial deck) 14 f_hbgk 4 10617 7170 = true := by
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
    · exact part_hbgkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbgkp
  · apply takeCell
    · decide +kernel
    · exact part_hbgkq
  · decide +kernel
  · decide +kernel

theorem part_hbgl : scan (.fork initial deck) 14 f_hbgl 4 11617 7171 = true := by decide +kernel
theorem part_hbg : scan (.fork initial deck) 15 f_hbg 3 617 716 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hbga
  · apply takeCell
    · decide +kernel
    · exact part_hbgb
  · apply takeCell
    · decide +kernel
    · exact part_hbgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbge
  · apply takeCell
    · decide +kernel
    · exact part_hbgf
  · apply takeCell
    · decide +kernel
    · exact part_hbgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbgk
  · apply takeCell
    · decide +kernel
    · exact part_hbgl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbha : scan (.fork initial deck) 14 f_hbha 4 717 7170 = true := by decide +kernel
theorem part_hbhj : scan (.fork initial deck) 14 f_hbhj 4 9717 7179 = true := by decide +kernel
theorem part_hbhm : scan (.fork initial deck) 14 f_hbhm 4 12717 7182 = true := by decide +kernel
theorem part_hbhn : scan (.fork initial deck) 14 f_hbhn 4 13717 7183 = true := by decide +kernel
theorem part_hbhp : scan (.fork initial deck) 14 f_hbhp 4 15717 7185 = true := by decide +kernel
theorem part_hbhq : scan (.fork initial deck) 14 f_hbhq 4 16717 7186 = true := by decide +kernel
theorem part_hbhr : scan (.fork initial deck) 14 f_hbhr 4 17717 7187 = true := by decide +kernel
theorem part_hbhs : scan (.fork initial deck) 14 f_hbhs 4 18717 7188 = true := by decide +kernel
theorem part_hbh : scan (.fork initial deck) 15 f_hbh 3 717 717 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hbha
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
    · exact part_hbhj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbhm
  · apply takeCell
    · decide +kernel
    · exact part_hbhn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbhp
  · apply takeCell
    · decide +kernel
    · exact part_hbhq
  · apply takeCell
    · decide +kernel
    · exact part_hbhr
  · apply takeCell
    · decide +kernel
    · exact part_hbhs

theorem part_hbia : scan (.fork initial deck) 14 f_hbia 4 817 7180 = true := by decide +kernel
theorem part_hbib : scan (.fork initial deck) 14 f_hbib 4 1817 7181 = true := by decide +kernel
theorem part_hbic : scan (.fork initial deck) 14 f_hbic 4 2817 7182 = true := by decide +kernel
theorem part_hbid : scan (.fork initial deck) 14 f_hbid 4 3817 7183 = true := by decide +kernel
theorem part_hbieb : scan (.fork initial deck) 13 f_hbieb 5 14817 71841 = true := by decide +kernel
theorem part_hbiec : scan (.fork initial deck) 13 f_hbiec 5 24817 71842 = true := by decide +kernel
theorem part_hbief : scan (.fork initial deck) 13 f_hbief 5 54817 71845 = true := by decide +kernel
theorem part_hbieg : scan (.fork initial deck) 13 f_hbieg 5 64817 71846 = true := by decide +kernel
theorem part_hbiek : scan (.fork initial deck) 13 f_hbiek 5 104817 71850 = true := by decide +kernel
theorem part_hbie : scan (.fork initial deck) 14 f_hbie 4 4817 7184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbieb
  · apply takeCell
    · decide +kernel
    · exact part_hbiec
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbief
  · apply takeCell
    · decide +kernel
    · exact part_hbieg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbiek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbif : scan (.fork initial deck) 14 f_hbif 4 5817 7185 = true := by decide +kernel
theorem part_hbig : scan (.fork initial deck) 14 f_hbig 4 6817 7186 = true := by decide +kernel
theorem part_hbih : scan (.fork initial deck) 14 f_hbih 4 7817 7187 = true := by decide +kernel
theorem part_hbii : scan (.fork initial deck) 14 f_hbii 4 8817 7188 = true := by decide +kernel
theorem part_hbij : scan (.fork initial deck) 14 f_hbij 4 9817 7189 = true := by decide +kernel
theorem part_hbik : scan (.fork initial deck) 14 f_hbik 4 10817 7190 = true := by decide +kernel
theorem part_hbim : scan (.fork initial deck) 14 f_hbim 4 12817 7192 = true := by decide +kernel
theorem part_hbi : scan (.fork initial deck) 15 f_hbi 3 817 718 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hbia
  · apply takeCell
    · decide +kernel
    · exact part_hbib
  · apply takeCell
    · decide +kernel
    · exact part_hbic
  · apply takeCell
    · decide +kernel
    · exact part_hbid
  · apply takeCell
    · decide +kernel
    · exact part_hbie
  · apply takeCell
    · decide +kernel
    · exact part_hbif
  · apply takeCell
    · decide +kernel
    · exact part_hbig
  · apply takeCell
    · decide +kernel
    · exact part_hbih
  · apply takeCell
    · decide +kernel
    · exact part_hbii
  · apply takeCell
    · decide +kernel
    · exact part_hbij
  · apply takeCell
    · decide +kernel
    · exact part_hbik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbj : scan (.fork initial deck) 15 f_hbj 3 917 719 = true := by decide +kernel
theorem part_hbkb : scan (.fork initial deck) 14 f_hbkb 4 2017 7201 = true := by decide +kernel
theorem part_hbkc : scan (.fork initial deck) 14 f_hbkc 4 3017 7202 = true := by decide +kernel
theorem part_hbkf : scan (.fork initial deck) 14 f_hbkf 4 6017 7205 = true := by decide +kernel
theorem part_hbkg : scan (.fork initial deck) 14 f_hbkg 4 7017 7206 = true := by decide +kernel
theorem part_hbkk : scan (.fork initial deck) 14 f_hbkk 4 11017 7210 = true := by decide +kernel
theorem part_hbko : scan (.fork initial deck) 14 f_hbko 4 15017 7214 = true := by decide +kernel
theorem part_hbkp : scan (.fork initial deck) 14 f_hbkp 4 16017 7215 = true := by decide +kernel
theorem part_hbk : scan (.fork initial deck) 15 f_hbk 3 1017 720 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbkb
  · apply takeCell
    · decide +kernel
    · exact part_hbkc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbkf
  · apply takeCell
    · decide +kernel
    · exact part_hbkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbko
  · apply takeCell
    · decide +kernel
    · exact part_hbkp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbl : scan (.fork initial deck) 15 f_hbl 3 1117 721 = true := by decide +kernel
theorem part_hbmf : scan (.fork initial deck) 14 f_hbmf 4 6217 7225 = true := by decide +kernel
theorem part_hbmg : scan (.fork initial deck) 14 f_hbmg 4 7217 7226 = true := by decide +kernel
theorem part_hbmh : scan (.fork initial deck) 14 f_hbmh 4 8217 7227 = true := by decide +kernel
theorem part_hbmi : scan (.fork initial deck) 14 f_hbmi 4 9217 7228 = true := by decide +kernel
theorem part_hbmo : scan (.fork initial deck) 14 f_hbmo 4 15217 7234 = true := by decide +kernel
theorem part_hbm : scan (.fork initial deck) 15 f_hbm 3 1217 722 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbmf
  · apply takeCell
    · decide +kernel
    · exact part_hbmg
  · apply takeCell
    · decide +kernel
    · exact part_hbmh
  · apply takeCell
    · decide +kernel
    · exact part_hbmi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hbo : scan (.fork initial deck) 15 f_hbo 3 1417 724 = true := by decide +kernel
theorem part_hb : scan (.fork initial deck) 16 f_hb 2 17 71 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hba
  · apply takeCell
    · decide +kernel
    · exact part_hbb
  · apply takeCell
    · decide +kernel
    · exact part_hbc
  · apply takeCell
    · decide +kernel
    · exact part_hbd
  · apply takeCell
    · decide +kernel
    · exact part_hbe
  · apply takeCell
    · decide +kernel
    · exact part_hbf
  · apply takeCell
    · decide +kernel
    · exact part_hbg
  · apply takeCell
    · decide +kernel
    · exact part_hbh
  · apply takeCell
    · decide +kernel
    · exact part_hbi
  · apply takeCell
    · decide +kernel
    · exact part_hbj
  · apply takeCell
    · decide +kernel
    · exact part_hbk
  · apply takeCell
    · decide +kernel
    · exact part_hbl
  · apply takeCell
    · decide +kernel
    · exact part_hbm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hca : scan (.fork initial deck) 15 f_hca 3 27 720 = true := by decide +kernel
theorem part_hcf : scan (.fork initial deck) 15 f_hcf 3 527 725 = true := by decide +kernel
theorem part_hch : scan (.fork initial deck) 15 f_hch 3 727 727 = true := by decide +kernel
theorem part_hcj : scan (.fork initial deck) 15 f_hcj 3 927 729 = true := by decide +kernel
theorem part_hcq : scan (.fork initial deck) 15 f_hcq 3 1627 736 = true := by decide +kernel
theorem part_hcr : scan (.fork initial deck) 15 f_hcr 3 1727 737 = true := by decide +kernel
theorem part_hc : scan (.fork initial deck) 16 f_hc 2 27 72 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hca
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hcf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hcq
  · apply takeCell
    · decide +kernel
    · exact part_hcr
  · decide +kernel

theorem part_hdc : scan (.fork initial deck) 15 f_hdc 3 237 732 = true := by decide +kernel
theorem part_hdd : scan (.fork initial deck) 15 f_hdd 3 337 733 = true := by decide +kernel
theorem part_hde : scan (.fork initial deck) 15 f_hde 3 437 734 = true := by decide +kernel
theorem part_hdf : scan (.fork initial deck) 15 f_hdf 3 537 735 = true := by decide +kernel
theorem part_hdg : scan (.fork initial deck) 15 f_hdg 3 637 736 = true := by decide +kernel
theorem part_hdh : scan (.fork initial deck) 15 f_hdh 3 737 737 = true := by decide +kernel
theorem part_hdi : scan (.fork initial deck) 15 f_hdi 3 837 738 = true := by decide +kernel
theorem part_hdj : scan (.fork initial deck) 15 f_hdj 3 937 739 = true := by decide +kernel
theorem part_hdo : scan (.fork initial deck) 15 f_hdo 3 1437 744 = true := by decide +kernel
theorem part_hd : scan (.fork initial deck) 16 f_hd 2 37 73 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hdc
  · apply takeCell
    · decide +kernel
    · exact part_hdd
  · apply takeCell
    · decide +kernel
    · exact part_hde
  · apply takeCell
    · decide +kernel
    · exact part_hdf
  · apply takeCell
    · decide +kernel
    · exact part_hdg
  · apply takeCell
    · decide +kernel
    · exact part_hdh
  · apply takeCell
    · decide +kernel
    · exact part_hdi
  · apply takeCell
    · decide +kernel
    · exact part_hdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hdo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_he : scan (.fork initial deck) 16 f_he 2 47 74 = true := by decide +kernel
theorem part_hfa : scan (.fork initial deck) 15 f_hfa 3 57 750 = true := by decide +kernel
theorem part_hfbf : scan (.fork initial deck) 14 f_hfbf 4 5157 7515 = true := by decide +kernel
theorem part_hfbg : scan (.fork initial deck) 14 f_hfbg 4 6157 7516 = true := by decide +kernel
theorem part_hfbl : scan (.fork initial deck) 14 f_hfbl 4 11157 7521 = true := by decide +kernel
theorem part_hfbq : scan (.fork initial deck) 14 f_hfbq 4 16157 7526 = true := by decide +kernel
theorem part_hfbs : scan (.fork initial deck) 14 f_hfbs 4 18157 7528 = true := by decide +kernel
theorem part_hfb : scan (.fork initial deck) 15 f_hfb 3 157 751 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfbf
  · apply takeCell
    · decide +kernel
    · exact part_hfbg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfbl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfbq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfbs

theorem part_hfc : scan (.fork initial deck) 15 f_hfc 3 257 752 = true := by decide +kernel
theorem part_hfd : scan (.fork initial deck) 15 f_hfd 3 357 753 = true := by decide +kernel
theorem part_hfe : scan (.fork initial deck) 15 f_hfe 3 457 754 = true := by decide +kernel
theorem part_hff : scan (.fork initial deck) 15 f_hff 3 557 755 = true := by decide +kernel
theorem part_hfgb : scan (.fork initial deck) 14 f_hfgb 4 1657 7561 = true := by decide +kernel
theorem part_hfgc : scan (.fork initial deck) 14 f_hfgc 4 2657 7562 = true := by decide +kernel
theorem part_hfge : scan (.fork initial deck) 14 f_hfge 4 4657 7564 = true := by decide +kernel
theorem part_hfgg : scan (.fork initial deck) 14 f_hfgg 4 6657 7566 = true := by decide +kernel
theorem part_hfg : scan (.fork initial deck) 15 f_hfg 3 657 756 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfgb
  · apply takeCell
    · decide +kernel
    · exact part_hfgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfgg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hfh : scan (.fork initial deck) 15 f_hfh 3 757 757 = true := by decide +kernel
theorem part_hfi : scan (.fork initial deck) 15 f_hfi 3 857 758 = true := by decide +kernel
theorem part_hfj : scan (.fork initial deck) 15 f_hfj 3 957 759 = true := by decide +kernel
theorem part_hfkb : scan (.fork initial deck) 14 f_hfkb 4 2057 7601 = true := by decide +kernel
theorem part_hfkc : scan (.fork initial deck) 14 f_hfkc 4 3057 7602 = true := by decide +kernel
theorem part_hfke : scan (.fork initial deck) 14 f_hfke 4 5057 7604 = true := by decide +kernel
theorem part_hfkf : scan (.fork initial deck) 14 f_hfkf 4 6057 7605 = true := by decide +kernel
theorem part_hfkg : scan (.fork initial deck) 14 f_hfkg 4 7057 7606 = true := by decide +kernel
theorem part_hfkh : scan (.fork initial deck) 14 f_hfkh 4 8057 7607 = true := by decide +kernel
theorem part_hfki : scan (.fork initial deck) 14 f_hfki 4 9057 7608 = true := by decide +kernel
theorem part_hfkk : scan (.fork initial deck) 14 f_hfkk 4 11057 7610 = true := by decide +kernel
theorem part_hfk : scan (.fork initial deck) 15 f_hfk 3 1057 760 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfkb
  · apply takeCell
    · decide +kernel
    · exact part_hfkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfke
  · apply takeCell
    · decide +kernel
    · exact part_hfkf
  · apply takeCell
    · decide +kernel
    · exact part_hfkg
  · apply takeCell
    · decide +kernel
    · exact part_hfkh
  · apply takeCell
    · decide +kernel
    · exact part_hfki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hflp : scan (.fork initial deck) 14 f_hflp 4 16157 7625 = true := by decide +kernel
theorem part_hflq : scan (.fork initial deck) 14 f_hflq 4 17157 7626 = true := by decide +kernel
theorem part_hflr : scan (.fork initial deck) 14 f_hflr 4 18157 7627 = true := by decide +kernel
theorem part_hfls : scan (.fork initial deck) 14 f_hfls 4 19157 7628 = true := by decide +kernel
theorem part_hfl : scan (.fork initial deck) 15 f_hfl 3 1157 761 = true := by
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
    · exact part_hflp
  · apply takeCell
    · decide +kernel
    · exact part_hflq
  · apply takeCell
    · decide +kernel
    · exact part_hflr
  · apply takeCell
    · decide +kernel
    · exact part_hfls

theorem part_hfma : scan (.fork initial deck) 14 f_hfma 4 1257 7620 = true := by decide +kernel
theorem part_hfmb : scan (.fork initial deck) 14 f_hfmb 4 2257 7621 = true := by decide +kernel
theorem part_hfmc : scan (.fork initial deck) 14 f_hfmc 4 3257 7622 = true := by decide +kernel
theorem part_hfme : scan (.fork initial deck) 14 f_hfme 4 5257 7624 = true := by decide +kernel
theorem part_hfmf : scan (.fork initial deck) 14 f_hfmf 4 6257 7625 = true := by decide +kernel
theorem part_hfmg : scan (.fork initial deck) 14 f_hfmg 4 7257 7626 = true := by decide +kernel
theorem part_hfmk : scan (.fork initial deck) 14 f_hfmk 4 11257 7630 = true := by decide +kernel
theorem part_hfm : scan (.fork initial deck) 15 f_hfm 3 1257 762 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hfma
  · apply takeCell
    · decide +kernel
    · exact part_hfmb
  · apply takeCell
    · decide +kernel
    · exact part_hfmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfme
  · apply takeCell
    · decide +kernel
    · exact part_hfmf
  · apply takeCell
    · decide +kernel
    · exact part_hfmg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hfn : scan (.fork initial deck) 15 f_hfn 3 1357 763 = true := by decide +kernel
theorem part_hfo : scan (.fork initial deck) 15 f_hfo 3 1457 764 = true := by decide +kernel
theorem part_hfp : scan (.fork initial deck) 15 f_hfp 3 1557 765 = true := by decide +kernel
theorem part_hfq : scan (.fork initial deck) 15 f_hfq 3 1657 766 = true := by decide +kernel
theorem part_hfr : scan (.fork initial deck) 15 f_hfr 3 1757 767 = true := by decide +kernel
theorem part_hfsd : scan (.fork initial deck) 14 f_hfsd 4 4857 7683 = true := by decide +kernel
theorem part_hfsf : scan (.fork initial deck) 14 f_hfsf 4 6857 7685 = true := by decide +kernel
theorem part_hfsi : scan (.fork initial deck) 14 f_hfsi 4 9857 7688 = true := by decide +kernel
theorem part_hfsk : scan (.fork initial deck) 14 f_hfsk 4 11857 7690 = true := by decide +kernel
theorem part_hfso : scan (.fork initial deck) 14 f_hfso 4 15857 7694 = true := by decide +kernel
theorem part_hfss : scan (.fork initial deck) 14 f_hfss 4 19857 7698 = true := by decide +kernel
theorem part_hfs : scan (.fork initial deck) 15 f_hfs 3 1857 768 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfsd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfsf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfsi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfsk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hfss

theorem part_hf : scan (.fork initial deck) 16 f_hf 2 57 75 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hfa
  · apply takeCell
    · decide +kernel
    · exact part_hfb
  · apply takeCell
    · decide +kernel
    · exact part_hfc
  · apply takeCell
    · decide +kernel
    · exact part_hfd
  · apply takeCell
    · decide +kernel
    · exact part_hfe
  · apply takeCell
    · decide +kernel
    · exact part_hff
  · apply takeCell
    · decide +kernel
    · exact part_hfg
  · apply takeCell
    · decide +kernel
    · exact part_hfh
  · apply takeCell
    · decide +kernel
    · exact part_hfi
  · apply takeCell
    · decide +kernel
    · exact part_hfj
  · apply takeCell
    · decide +kernel
    · exact part_hfk
  · apply takeCell
    · decide +kernel
    · exact part_hfl
  · apply takeCell
    · decide +kernel
    · exact part_hfm
  · apply takeCell
    · decide +kernel
    · exact part_hfn
  · apply takeCell
    · decide +kernel
    · exact part_hfo
  · apply takeCell
    · decide +kernel
    · exact part_hfp
  · apply takeCell
    · decide +kernel
    · exact part_hfq
  · apply takeCell
    · decide +kernel
    · exact part_hfr
  · apply takeCell
    · decide +kernel
    · exact part_hfs

theorem part_hga : scan (.fork initial deck) 15 f_hga 3 67 760 = true := by decide +kernel
theorem part_hgb : scan (.fork initial deck) 15 f_hgb 3 167 761 = true := by decide +kernel
theorem part_hgc : scan (.fork initial deck) 15 f_hgc 3 267 762 = true := by decide +kernel
theorem part_hgk : scan (.fork initial deck) 15 f_hgk 3 1067 770 = true := by decide +kernel
theorem part_hgo : scan (.fork initial deck) 15 f_hgo 3 1467 774 = true := by decide +kernel
theorem part_hgp : scan (.fork initial deck) 15 f_hgp 3 1567 775 = true := by decide +kernel
theorem part_hg : scan (.fork initial deck) 16 f_hg 2 67 76 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hga
  · apply takeCell
    · decide +kernel
    · exact part_hgb
  · apply takeCell
    · decide +kernel
    · exact part_hgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hgo
  · apply takeCell
    · decide +kernel
    · exact part_hgp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hhaa : scan (.fork initial deck) 14 f_hhaa 4 77 7700 = true := by decide +kernel
theorem part_hhab : scan (.fork initial deck) 14 f_hhab 4 1077 7701 = true := by decide +kernel
theorem part_hhac : scan (.fork initial deck) 14 f_hhac 4 2077 7702 = true := by decide +kernel
theorem part_hhad : scan (.fork initial deck) 14 f_hhad 4 3077 7703 = true := by decide +kernel
theorem part_hhae : scan (.fork initial deck) 14 f_hhae 4 4077 7704 = true := by decide +kernel
theorem part_hhah : scan (.fork initial deck) 14 f_hhah 4 7077 7707 = true := by decide +kernel
theorem part_hhaj : scan (.fork initial deck) 14 f_hhaj 4 9077 7709 = true := by decide +kernel
theorem part_hha : scan (.fork initial deck) 15 f_hha 3 77 770 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hhaa
  · apply takeCell
    · decide +kernel
    · exact part_hhab
  · apply takeCell
    · decide +kernel
    · exact part_hhac
  · apply takeCell
    · decide +kernel
    · exact part_hhad
  · apply takeCell
    · decide +kernel
    · exact part_hhae
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hhah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hhaj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hhb : scan (.fork initial deck) 15 f_hhb 3 177 771 = true := by decide +kernel
theorem part_hhc : scan (.fork initial deck) 15 f_hhc 3 277 772 = true := by decide +kernel
theorem part_hhd : scan (.fork initial deck) 15 f_hhd 3 377 773 = true := by decide +kernel
theorem part_hhe : scan (.fork initial deck) 15 f_hhe 3 477 774 = true := by decide +kernel
theorem part_hhf : scan (.fork initial deck) 15 f_hhf 3 577 775 = true := by decide +kernel
theorem part_hhg : scan (.fork initial deck) 15 f_hhg 3 677 776 = true := by decide +kernel
theorem part_hhhh : scan (.fork initial deck) 14 f_hhhh 4 7777 7777 = true := by decide +kernel
theorem part_hhhi : scan (.fork initial deck) 14 f_hhhi 4 8777 7778 = true := by decide +kernel
theorem part_hhhj : scan (.fork initial deck) 14 f_hhhj 4 9777 7779 = true := by decide +kernel
theorem part_hhho : scan (.fork initial deck) 14 f_hhho 4 14777 7784 = true := by decide +kernel
theorem part_hhh : scan (.fork initial deck) 15 f_hhh 3 777 777 = true := by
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
    · exact part_hhhh
  · apply takeCell
    · decide +kernel
    · exact part_hhhi
  · apply takeCell
    · decide +kernel
    · exact part_hhhj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hhho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hhi : scan (.fork initial deck) 15 f_hhi 3 877 778 = true := by decide +kernel
theorem part_hh : scan (.fork initial deck) 16 f_hh 2 77 77 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hha
  · apply takeCell
    · decide +kernel
    · exact part_hhb
  · apply takeCell
    · decide +kernel
    · exact part_hhc
  · apply takeCell
    · decide +kernel
    · exact part_hhd
  · apply takeCell
    · decide +kernel
    · exact part_hhe
  · apply takeCell
    · decide +kernel
    · exact part_hhf
  · apply takeCell
    · decide +kernel
    · exact part_hhg
  · apply takeCell
    · decide +kernel
    · exact part_hhh
  · apply takeCell
    · decide +kernel
    · exact part_hhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hia : scan (.fork initial deck) 15 f_hia 3 87 780 = true := by decide +kernel
theorem part_hib : scan (.fork initial deck) 15 f_hib 3 187 781 = true := by decide +kernel
theorem part_hic : scan (.fork initial deck) 15 f_hic 3 287 782 = true := by decide +kernel
theorem part_hid : scan (.fork initial deck) 15 f_hid 3 387 783 = true := by decide +kernel
theorem part_hied : scan (.fork initial deck) 14 f_hied 4 3487 7843 = true := by decide +kernel
theorem part_hiee : scan (.fork initial deck) 14 f_hiee 4 4487 7844 = true := by decide +kernel
theorem part_hief : scan (.fork initial deck) 14 f_hief 4 5487 7845 = true := by decide +kernel
theorem part_hiel : scan (.fork initial deck) 14 f_hiel 4 11487 7851 = true := by decide +kernel
theorem part_hie : scan (.fork initial deck) 15 f_hie 3 487 784 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hied
  · apply takeCell
    · decide +kernel
    · exact part_hiee
  · apply takeCell
    · decide +kernel
    · exact part_hief
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hiel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hif : scan (.fork initial deck) 15 f_hif 3 587 785 = true := by decide +kernel
theorem part_hig : scan (.fork initial deck) 15 f_hig 3 687 786 = true := by decide +kernel
theorem part_hii : scan (.fork initial deck) 15 f_hii 3 887 788 = true := by decide +kernel
theorem part_hij : scan (.fork initial deck) 15 f_hij 3 987 789 = true := by decide +kernel
theorem part_hik : scan (.fork initial deck) 15 f_hik 3 1087 790 = true := by decide +kernel
theorem part_hi : scan (.fork initial deck) 16 f_hi 2 87 78 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hia
  · apply takeCell
    · decide +kernel
    · exact part_hib
  · apply takeCell
    · decide +kernel
    · exact part_hic
  · apply takeCell
    · decide +kernel
    · exact part_hid
  · apply takeCell
    · decide +kernel
    · exact part_hie
  · apply takeCell
    · decide +kernel
    · exact part_hif
  · apply takeCell
    · decide +kernel
    · exact part_hig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hii
  · apply takeCell
    · decide +kernel
    · exact part_hij
  · apply takeCell
    · decide +kernel
    · exact part_hik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hja : scan (.fork initial deck) 15 f_hja 3 97 790 = true := by decide +kernel
theorem part_hjb : scan (.fork initial deck) 15 f_hjb 3 197 791 = true := by decide +kernel
theorem part_hjc : scan (.fork initial deck) 15 f_hjc 3 297 792 = true := by decide +kernel
theorem part_hjdc : scan (.fork initial deck) 14 f_hjdc 4 2397 7932 = true := by decide +kernel
theorem part_hjdd : scan (.fork initial deck) 14 f_hjdd 4 3397 7933 = true := by decide +kernel
theorem part_hjde : scan (.fork initial deck) 14 f_hjde 4 4397 7934 = true := by decide +kernel
theorem part_hjdg : scan (.fork initial deck) 14 f_hjdg 4 6397 7936 = true := by decide +kernel
theorem part_hjdh : scan (.fork initial deck) 14 f_hjdh 4 7397 7937 = true := by decide +kernel
theorem part_hjdi : scan (.fork initial deck) 14 f_hjdi 4 8397 7938 = true := by decide +kernel
theorem part_hjdk : scan (.fork initial deck) 14 f_hjdk 4 10397 7940 = true := by decide +kernel
theorem part_hjd : scan (.fork initial deck) 15 f_hjd 3 397 793 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjdc
  · apply takeCell
    · decide +kernel
    · exact part_hjdd
  · apply takeCell
    · decide +kernel
    · exact part_hjde
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjdg
  · apply takeCell
    · decide +kernel
    · exact part_hjdh
  · apply takeCell
    · decide +kernel
    · exact part_hjdi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hje : scan (.fork initial deck) 15 f_hje 3 497 794 = true := by decide +kernel
theorem part_hjfa : scan (.fork initial deck) 14 f_hjfa 4 597 7950 = true := by decide +kernel
theorem part_hjfc : scan (.fork initial deck) 14 f_hjfc 4 2597 7952 = true := by decide +kernel
theorem part_hjff : scan (.fork initial deck) 14 f_hjff 4 5597 7955 = true := by decide +kernel
theorem part_hjfg : scan (.fork initial deck) 14 f_hjfg 4 6597 7956 = true := by decide +kernel
theorem part_hjfh : scan (.fork initial deck) 14 f_hjfh 4 7597 7957 = true := by decide +kernel
theorem part_hjfi : scan (.fork initial deck) 14 f_hjfi 4 8597 7958 = true := by decide +kernel
theorem part_hjfj : scan (.fork initial deck) 14 f_hjfj 4 9597 7959 = true := by decide +kernel
theorem part_hjf : scan (.fork initial deck) 15 f_hjf 3 597 795 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hjfa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjfc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjff
  · apply takeCell
    · decide +kernel
    · exact part_hjfg
  · apply takeCell
    · decide +kernel
    · exact part_hjfh
  · apply takeCell
    · decide +kernel
    · exact part_hjfi
  · apply takeCell
    · decide +kernel
    · exact part_hjfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hjg : scan (.fork initial deck) 15 f_hjg 3 697 796 = true := by decide +kernel
theorem part_hjha : scan (.fork initial deck) 14 f_hjha 4 797 7970 = true := by decide +kernel
theorem part_hjhc : scan (.fork initial deck) 14 f_hjhc 4 2797 7972 = true := by decide +kernel
theorem part_hjhe : scan (.fork initial deck) 14 f_hjhe 4 4797 7974 = true := by decide +kernel
theorem part_hjhf : scan (.fork initial deck) 14 f_hjhf 4 5797 7975 = true := by decide +kernel
theorem part_hjhg : scan (.fork initial deck) 14 f_hjhg 4 6797 7976 = true := by decide +kernel
theorem part_hjhi : scan (.fork initial deck) 14 f_hjhi 4 8797 7978 = true := by decide +kernel
theorem part_hjhj : scan (.fork initial deck) 14 f_hjhj 4 9797 7979 = true := by decide +kernel
theorem part_hjhq : scan (.fork initial deck) 14 f_hjhq 4 16797 7986 = true := by decide +kernel
theorem part_hjh : scan (.fork initial deck) 15 f_hjh 3 797 797 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hjha
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjhc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjhe
  · apply takeCell
    · decide +kernel
    · exact part_hjhf
  · apply takeCell
    · decide +kernel
    · exact part_hjhg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjhi
  · apply takeCell
    · decide +kernel
    · exact part_hjhj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjhq
  · decide +kernel
  · decide +kernel

theorem part_hji : scan (.fork initial deck) 15 f_hji 3 897 798 = true := by decide +kernel
theorem part_hjja : scan (.fork initial deck) 14 f_hjja 4 997 7990 = true := by decide +kernel
theorem part_hjjb : scan (.fork initial deck) 14 f_hjjb 4 1997 7991 = true := by decide +kernel
theorem part_hjjj : scan (.fork initial deck) 14 f_hjjj 4 9997 7999 = true := by decide +kernel
theorem part_hjjo : scan (.fork initial deck) 14 f_hjjo 4 14997 8004 = true := by decide +kernel
theorem part_hjj : scan (.fork initial deck) 15 f_hjj 3 997 799 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hjja
  · apply takeCell
    · decide +kernel
    · exact part_hjjb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hjkb : scan (.fork initial deck) 14 f_hjkb 4 2097 8001 = true := by decide +kernel
theorem part_hjke : scan (.fork initial deck) 14 f_hjke 4 5097 8004 = true := by decide +kernel
theorem part_hjkh : scan (.fork initial deck) 14 f_hjkh 4 8097 8007 = true := by decide +kernel
theorem part_hjkk : scan (.fork initial deck) 14 f_hjkk 4 11097 8010 = true := by decide +kernel
theorem part_hjkl : scan (.fork initial deck) 14 f_hjkl 4 12097 8011 = true := by decide +kernel
theorem part_hjkm : scan (.fork initial deck) 14 f_hjkm 4 13097 8012 = true := by decide +kernel
theorem part_hjkn : scan (.fork initial deck) 14 f_hjkn 4 14097 8013 = true := by decide +kernel
theorem part_hjko : scan (.fork initial deck) 14 f_hjko 4 15097 8014 = true := by decide +kernel
theorem part_hjkq : scan (.fork initial deck) 14 f_hjkq 4 17097 8016 = true := by decide +kernel
theorem part_hjk : scan (.fork initial deck) 15 f_hjk 3 1097 800 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjkb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjke
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjkh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjkk
  · apply takeCell
    · decide +kernel
    · exact part_hjkl
  · apply takeCell
    · decide +kernel
    · exact part_hjkm
  · apply takeCell
    · decide +kernel
    · exact part_hjkn
  · apply takeCell
    · decide +kernel
    · exact part_hjko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hjkq
  · decide +kernel
  · decide +kernel

theorem part_hjl : scan (.fork initial deck) 15 f_hjl 3 1197 801 = true := by decide +kernel
theorem part_hj : scan (.fork initial deck) 16 f_hj 2 97 79 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hja
  · apply takeCell
    · decide +kernel
    · exact part_hjb
  · apply takeCell
    · decide +kernel
    · exact part_hjc
  · apply takeCell
    · decide +kernel
    · exact part_hjd
  · apply takeCell
    · decide +kernel
    · exact part_hje
  · apply takeCell
    · decide +kernel
    · exact part_hjf
  · apply takeCell
    · decide +kernel
    · exact part_hjg
  · apply takeCell
    · decide +kernel
    · exact part_hjh
  · apply takeCell
    · decide +kernel
    · exact part_hji
  · apply takeCell
    · decide +kernel
    · exact part_hjj
  · apply takeCell
    · decide +kernel
    · exact part_hjk
  · apply takeCell
    · decide +kernel
    · exact part_hjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hkc : scan (.fork initial deck) 15 f_hkc 3 307 802 = true := by decide +kernel
theorem part_hkd : scan (.fork initial deck) 15 f_hkd 3 407 803 = true := by decide +kernel
theorem part_hke : scan (.fork initial deck) 15 f_hke 3 507 804 = true := by decide +kernel
theorem part_hkf : scan (.fork initial deck) 15 f_hkf 3 607 805 = true := by decide +kernel
theorem part_hkg : scan (.fork initial deck) 15 f_hkg 3 707 806 = true := by decide +kernel
theorem part_hkh : scan (.fork initial deck) 15 f_hkh 3 807 807 = true := by decide +kernel
theorem part_hki : scan (.fork initial deck) 15 f_hki 3 907 808 = true := by decide +kernel
theorem part_hkj : scan (.fork initial deck) 15 f_hkj 3 1007 809 = true := by decide +kernel
theorem part_hkk : scan (.fork initial deck) 15 f_hkk 3 1107 810 = true := by decide +kernel
theorem part_hkl : scan (.fork initial deck) 15 f_hkl 3 1207 811 = true := by decide +kernel
theorem part_hkm : scan (.fork initial deck) 15 f_hkm 3 1307 812 = true := by decide +kernel
theorem part_hk : scan (.fork initial deck) 16 f_hk 2 107 80 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hkc
  · apply takeCell
    · decide +kernel
    · exact part_hkd
  · apply takeCell
    · decide +kernel
    · exact part_hke
  · apply takeCell
    · decide +kernel
    · exact part_hkf
  · apply takeCell
    · decide +kernel
    · exact part_hkg
  · apply takeCell
    · decide +kernel
    · exact part_hkh
  · apply takeCell
    · decide +kernel
    · exact part_hki
  · apply takeCell
    · decide +kernel
    · exact part_hkj
  · apply takeCell
    · decide +kernel
    · exact part_hkk
  · apply takeCell
    · decide +kernel
    · exact part_hkl
  · apply takeCell
    · decide +kernel
    · exact part_hkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hle : scan (.fork initial deck) 15 f_hle 3 517 814 = true := by decide +kernel
theorem part_hlf : scan (.fork initial deck) 15 f_hlf 3 617 815 = true := by decide +kernel
theorem part_hlg : scan (.fork initial deck) 15 f_hlg 3 717 816 = true := by decide +kernel
theorem part_hlh : scan (.fork initial deck) 15 f_hlh 3 817 817 = true := by decide +kernel
theorem part_hli : scan (.fork initial deck) 15 f_hli 3 917 818 = true := by decide +kernel
theorem part_hljl : scan (.fork initial deck) 14 f_hljl 4 12017 8201 = true := by decide +kernel
theorem part_hljm : scan (.fork initial deck) 14 f_hljm 4 13017 8202 = true := by decide +kernel
theorem part_hljn : scan (.fork initial deck) 14 f_hljn 4 14017 8203 = true := by decide +kernel
theorem part_hljo : scan (.fork initial deck) 14 f_hljo 4 15017 8204 = true := by decide +kernel
theorem part_hljp : scan (.fork initial deck) 14 f_hljp 4 16017 8205 = true := by decide +kernel
theorem part_hlj : scan (.fork initial deck) 15 f_hlj 3 1017 819 = true := by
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
    · exact part_hljl
  · apply takeCell
    · decide +kernel
    · exact part_hljm
  · apply takeCell
    · decide +kernel
    · exact part_hljn
  · apply takeCell
    · decide +kernel
    · exact part_hljo
  · apply takeCell
    · decide +kernel
    · exact part_hljp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hlkg : scan (.fork initial deck) 14 f_hlkg 4 7117 8206 = true := by decide +kernel
theorem part_hlkl : scan (.fork initial deck) 14 f_hlkl 4 12117 8211 = true := by decide +kernel
theorem part_hlkm : scan (.fork initial deck) 14 f_hlkm 4 13117 8212 = true := by decide +kernel
theorem part_hlkn : scan (.fork initial deck) 14 f_hlkn 4 14117 8213 = true := by decide +kernel
theorem part_hlkp : scan (.fork initial deck) 14 f_hlkp 4 16117 8215 = true := by decide +kernel
theorem part_hlk : scan (.fork initial deck) 15 f_hlk 3 1117 820 = true := by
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
    · exact part_hlkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hlkl
  · apply takeCell
    · decide +kernel
    · exact part_hlkm
  · apply takeCell
    · decide +kernel
    · exact part_hlkn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hlkp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hllg : scan (.fork initial deck) 14 f_hllg 4 7217 8216 = true := by decide +kernel
theorem part_hllh : scan (.fork initial deck) 14 f_hllh 4 8217 8217 = true := by decide +kernel
theorem part_hlli : scan (.fork initial deck) 14 f_hlli 4 9217 8218 = true := by decide +kernel
theorem part_hllj : scan (.fork initial deck) 14 f_hllj 4 10217 8219 = true := by decide +kernel
theorem part_hllk : scan (.fork initial deck) 14 f_hllk 4 11217 8220 = true := by decide +kernel
theorem part_hlll : scan (.fork initial deck) 14 f_hlll 4 12217 8221 = true := by decide +kernel
theorem part_hllm : scan (.fork initial deck) 14 f_hllm 4 13217 8222 = true := by decide +kernel
theorem part_hlln : scan (.fork initial deck) 14 f_hlln 4 14217 8223 = true := by decide +kernel
theorem part_hllp : scan (.fork initial deck) 14 f_hllp 4 16217 8225 = true := by decide +kernel
theorem part_hllq : scan (.fork initial deck) 14 f_hllq 4 17217 8226 = true := by decide +kernel
theorem part_hll : scan (.fork initial deck) 15 f_hll 3 1217 821 = true := by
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
    · exact part_hllg
  · apply takeCell
    · decide +kernel
    · exact part_hllh
  · apply takeCell
    · decide +kernel
    · exact part_hlli
  · apply takeCell
    · decide +kernel
    · exact part_hllj
  · apply takeCell
    · decide +kernel
    · exact part_hllk
  · apply takeCell
    · decide +kernel
    · exact part_hlll
  · apply takeCell
    · decide +kernel
    · exact part_hllm
  · apply takeCell
    · decide +kernel
    · exact part_hlln
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hllp
  · apply takeCell
    · decide +kernel
    · exact part_hllq
  · decide +kernel
  · decide +kernel

theorem part_hlmj : scan (.fork initial deck) 14 f_hlmj 4 10317 8229 = true := by decide +kernel
theorem part_hlmk : scan (.fork initial deck) 14 f_hlmk 4 11317 8230 = true := by decide +kernel
theorem part_hlml : scan (.fork initial deck) 14 f_hlml 4 12317 8231 = true := by decide +kernel
theorem part_hlmn : scan (.fork initial deck) 14 f_hlmn 4 14317 8233 = true := by decide +kernel
theorem part_hlmo : scan (.fork initial deck) 14 f_hlmo 4 15317 8234 = true := by decide +kernel
theorem part_hlmp : scan (.fork initial deck) 14 f_hlmp 4 16317 8235 = true := by decide +kernel
theorem part_hlm : scan (.fork initial deck) 15 f_hlm 3 1317 822 = true := by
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
    · exact part_hlmj
  · apply takeCell
    · decide +kernel
    · exact part_hlmk
  · apply takeCell
    · decide +kernel
    · exact part_hlml
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hlmn
  · apply takeCell
    · decide +kernel
    · exact part_hlmo
  · apply takeCell
    · decide +kernel
    · exact part_hlmp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hl : scan (.fork initial deck) 16 f_hl 2 117 81 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hle
  · apply takeCell
    · decide +kernel
    · exact part_hlf
  · apply takeCell
    · decide +kernel
    · exact part_hlg
  · apply takeCell
    · decide +kernel
    · exact part_hlh
  · apply takeCell
    · decide +kernel
    · exact part_hli
  · apply takeCell
    · decide +kernel
    · exact part_hlj
  · apply takeCell
    · decide +kernel
    · exact part_hlk
  · apply takeCell
    · decide +kernel
    · exact part_hll
  · apply takeCell
    · decide +kernel
    · exact part_hlm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hme : scan (.fork initial deck) 15 f_hme 3 527 824 = true := by decide +kernel
theorem part_hmf : scan (.fork initial deck) 15 f_hmf 3 627 825 = true := by decide +kernel
theorem part_hmg : scan (.fork initial deck) 15 f_hmg 3 727 826 = true := by decide +kernel
theorem part_hmh : scan (.fork initial deck) 15 f_hmh 3 827 827 = true := by decide +kernel
theorem part_hmi : scan (.fork initial deck) 15 f_hmi 3 927 828 = true := by decide +kernel
theorem part_hmj : scan (.fork initial deck) 15 f_hmj 3 1027 829 = true := by decide +kernel
theorem part_hmk : scan (.fork initial deck) 15 f_hmk 3 1127 830 = true := by decide +kernel
theorem part_hml : scan (.fork initial deck) 15 f_hml 3 1227 831 = true := by decide +kernel
theorem part_hmm : scan (.fork initial deck) 15 f_hmm 3 1327 832 = true := by decide +kernel
theorem part_hmn : scan (.fork initial deck) 15 f_hmn 3 1427 833 = true := by decide +kernel
theorem part_hmo : scan (.fork initial deck) 15 f_hmo 3 1527 834 = true := by decide +kernel
theorem part_hm : scan (.fork initial deck) 16 f_hm 2 127 82 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hme
  · apply takeCell
    · decide +kernel
    · exact part_hmf
  · apply takeCell
    · decide +kernel
    · exact part_hmg
  · apply takeCell
    · decide +kernel
    · exact part_hmh
  · apply takeCell
    · decide +kernel
    · exact part_hmi
  · apply takeCell
    · decide +kernel
    · exact part_hmj
  · apply takeCell
    · decide +kernel
    · exact part_hmk
  · apply takeCell
    · decide +kernel
    · exact part_hml
  · apply takeCell
    · decide +kernel
    · exact part_hmm
  · apply takeCell
    · decide +kernel
    · exact part_hmn
  · apply takeCell
    · decide +kernel
    · exact part_hmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hnh : scan (.fork initial deck) 15 f_hnh 3 837 837 = true := by decide +kernel
theorem part_hni : scan (.fork initial deck) 15 f_hni 3 937 838 = true := by decide +kernel
theorem part_hnjf : scan (.fork initial deck) 14 f_hnjf 4 6037 8395 = true := by decide +kernel
theorem part_hnjj : scan (.fork initial deck) 14 f_hnjj 4 10037 8399 = true := by decide +kernel
theorem part_hnjl : scan (.fork initial deck) 14 f_hnjl 4 12037 8401 = true := by decide +kernel
theorem part_hnjm : scan (.fork initial deck) 14 f_hnjm 4 13037 8402 = true := by decide +kernel
theorem part_hnj : scan (.fork initial deck) 15 f_hnj 3 1037 839 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hnjf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hnjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hnjl
  · apply takeCell
    · decide +kernel
    · exact part_hnjm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hnkf : scan (.fork initial deck) 14 f_hnkf 4 6137 8405 = true := by decide +kernel
theorem part_hnki : scan (.fork initial deck) 14 f_hnki 4 9137 8408 = true := by decide +kernel
theorem part_hnkjl : scan (.fork initial deck) 13 f_hnkjl 5 120137 84101 = true := by decide +kernel
theorem part_hnkj : scan (.fork initial deck) 14 f_hnkj 4 10137 8409 = true := by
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
    · exact part_hnkjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hnkk : scan (.fork initial deck) 14 f_hnkk 4 11137 8410 = true := by decide +kernel
theorem part_hnk : scan (.fork initial deck) 15 f_hnk 3 1137 840 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hnkf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hnki
  · apply takeCell
    · decide +kernel
    · exact part_hnkj
  · apply takeCell
    · decide +kernel
    · exact part_hnkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hnl : scan (.fork initial deck) 15 f_hnl 3 1237 841 = true := by decide +kernel
theorem part_hnm : scan (.fork initial deck) 15 f_hnm 3 1337 842 = true := by decide +kernel
theorem part_hnn : scan (.fork initial deck) 15 f_hnn 3 1437 843 = true := by decide +kernel
theorem part_hnoi : scan (.fork initial deck) 14 f_hnoi 4 9537 8448 = true := by decide +kernel
theorem part_hnoj : scan (.fork initial deck) 14 f_hnoj 4 10537 8449 = true := by decide +kernel
theorem part_hnoo : scan (.fork initial deck) 14 f_hnoo 4 15537 8454 = true := by decide +kernel
theorem part_hnop : scan (.fork initial deck) 14 f_hnop 4 16537 8455 = true := by decide +kernel
theorem part_hno : scan (.fork initial deck) 15 f_hno 3 1537 844 = true := by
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
    · exact part_hnoi
  · apply takeCell
    · decide +kernel
    · exact part_hnoj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hnoo
  · apply takeCell
    · decide +kernel
    · exact part_hnop
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hn : scan (.fork initial deck) 16 f_hn 2 137 83 = true := by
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
    · exact part_hnh
  · apply takeCell
    · decide +kernel
    · exact part_hni
  · apply takeCell
    · decide +kernel
    · exact part_hnj
  · apply takeCell
    · decide +kernel
    · exact part_hnk
  · apply takeCell
    · decide +kernel
    · exact part_hnl
  · apply takeCell
    · decide +kernel
    · exact part_hnm
  · apply takeCell
    · decide +kernel
    · exact part_hnn
  · apply takeCell
    · decide +kernel
    · exact part_hno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hog : scan (.fork initial deck) 15 f_hog 3 747 846 = true := by decide +kernel
theorem part_hoha : scan (.fork initial deck) 14 f_hoha 4 847 8470 = true := by decide +kernel
theorem part_hohb : scan (.fork initial deck) 14 f_hohb 4 1847 8471 = true := by decide +kernel
theorem part_hohc : scan (.fork initial deck) 14 f_hohc 4 2847 8472 = true := by decide +kernel
theorem part_hohd : scan (.fork initial deck) 14 f_hohd 4 3847 8473 = true := by decide +kernel
theorem part_hohe : scan (.fork initial deck) 14 f_hohe 4 4847 8474 = true := by decide +kernel
theorem part_hohf : scan (.fork initial deck) 14 f_hohf 4 5847 8475 = true := by decide +kernel
theorem part_hohg : scan (.fork initial deck) 14 f_hohg 4 6847 8476 = true := by decide +kernel
theorem part_hohh : scan (.fork initial deck) 14 f_hohh 4 7847 8477 = true := by decide +kernel
theorem part_hohi : scan (.fork initial deck) 14 f_hohi 4 8847 8478 = true := by decide +kernel
theorem part_hohj : scan (.fork initial deck) 14 f_hohj 4 9847 8479 = true := by decide +kernel
theorem part_hoh : scan (.fork initial deck) 15 f_hoh 3 847 847 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hoha
  · apply takeCell
    · decide +kernel
    · exact part_hohb
  · apply takeCell
    · decide +kernel
    · exact part_hohc
  · apply takeCell
    · decide +kernel
    · exact part_hohd
  · apply takeCell
    · decide +kernel
    · exact part_hohe
  · apply takeCell
    · decide +kernel
    · exact part_hohf
  · apply takeCell
    · decide +kernel
    · exact part_hohg
  · apply takeCell
    · decide +kernel
    · exact part_hohh
  · apply takeCell
    · decide +kernel
    · exact part_hohi
  · apply takeCell
    · decide +kernel
    · exact part_hohj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hoia : scan (.fork initial deck) 14 f_hoia 4 947 8480 = true := by decide +kernel
theorem part_hoic : scan (.fork initial deck) 14 f_hoic 4 2947 8482 = true := by decide +kernel
theorem part_hoid : scan (.fork initial deck) 14 f_hoid 4 3947 8483 = true := by decide +kernel
theorem part_hoie : scan (.fork initial deck) 14 f_hoie 4 4947 8484 = true := by decide +kernel
theorem part_hoif : scan (.fork initial deck) 14 f_hoif 4 5947 8485 = true := by decide +kernel
theorem part_hoig : scan (.fork initial deck) 14 f_hoig 4 6947 8486 = true := by decide +kernel
theorem part_hoii : scan (.fork initial deck) 14 f_hoii 4 8947 8488 = true := by decide +kernel
theorem part_hoij : scan (.fork initial deck) 14 f_hoij 4 9947 8489 = true := by decide +kernel
theorem part_hoik : scan (.fork initial deck) 14 f_hoik 4 10947 8490 = true := by decide +kernel
theorem part_hoi : scan (.fork initial deck) 15 f_hoi 3 947 848 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hoia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoic
  · apply takeCell
    · decide +kernel
    · exact part_hoid
  · apply takeCell
    · decide +kernel
    · exact part_hoie
  · apply takeCell
    · decide +kernel
    · exact part_hoif
  · apply takeCell
    · decide +kernel
    · exact part_hoig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoii
  · apply takeCell
    · decide +kernel
    · exact part_hoij
  · apply takeCell
    · decide +kernel
    · exact part_hoik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hojc : scan (.fork initial deck) 14 f_hojc 4 3047 8492 = true := by decide +kernel
theorem part_hojd : scan (.fork initial deck) 14 f_hojd 4 4047 8493 = true := by decide +kernel
theorem part_hoje : scan (.fork initial deck) 14 f_hoje 4 5047 8494 = true := by decide +kernel
theorem part_hojg : scan (.fork initial deck) 14 f_hojg 4 7047 8496 = true := by decide +kernel
theorem part_hoji : scan (.fork initial deck) 14 f_hoji 4 9047 8498 = true := by decide +kernel
theorem part_hojj : scan (.fork initial deck) 14 f_hojj 4 10047 8499 = true := by decide +kernel
theorem part_hojk : scan (.fork initial deck) 14 f_hojk 4 11047 8500 = true := by decide +kernel
theorem part_hojl : scan (.fork initial deck) 14 f_hojl 4 12047 8501 = true := by decide +kernel
theorem part_hoj : scan (.fork initial deck) 15 f_hoj 3 1047 849 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hojc
  · apply takeCell
    · decide +kernel
    · exact part_hojd
  · apply takeCell
    · decide +kernel
    · exact part_hoje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hojg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoji
  · apply takeCell
    · decide +kernel
    · exact part_hojj
  · apply takeCell
    · decide +kernel
    · exact part_hojk
  · apply takeCell
    · decide +kernel
    · exact part_hojl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hoke : scan (.fork initial deck) 14 f_hoke 4 5147 8504 = true := by decide +kernel
theorem part_hokg : scan (.fork initial deck) 14 f_hokg 4 7147 8506 = true := by decide +kernel
theorem part_hokh : scan (.fork initial deck) 14 f_hokh 4 8147 8507 = true := by decide +kernel
theorem part_hoki : scan (.fork initial deck) 14 f_hoki 4 9147 8508 = true := by decide +kernel
theorem part_hokj : scan (.fork initial deck) 14 f_hokj 4 10147 8509 = true := by decide +kernel
theorem part_hokk : scan (.fork initial deck) 14 f_hokk 4 11147 8510 = true := by decide +kernel
theorem part_hokl : scan (.fork initial deck) 14 f_hokl 4 12147 8511 = true := by decide +kernel
theorem part_hokn : scan (.fork initial deck) 14 f_hokn 4 14147 8513 = true := by decide +kernel
theorem part_hok : scan (.fork initial deck) 15 f_hok 3 1147 850 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hokg
  · apply takeCell
    · decide +kernel
    · exact part_hokh
  · apply takeCell
    · decide +kernel
    · exact part_hoki
  · apply takeCell
    · decide +kernel
    · exact part_hokj
  · apply takeCell
    · decide +kernel
    · exact part_hokk
  · apply takeCell
    · decide +kernel
    · exact part_hokl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hokn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_holf : scan (.fork initial deck) 14 f_holf 4 6247 8515 = true := by decide +kernel
theorem part_holg : scan (.fork initial deck) 14 f_holg 4 7247 8516 = true := by decide +kernel
theorem part_holh : scan (.fork initial deck) 14 f_holh 4 8247 8517 = true := by decide +kernel
theorem part_holi : scan (.fork initial deck) 14 f_holi 4 9247 8518 = true := by decide +kernel
theorem part_holk : scan (.fork initial deck) 14 f_holk 4 11247 8520 = true := by decide +kernel
theorem part_holm : scan (.fork initial deck) 14 f_holm 4 13247 8522 = true := by decide +kernel
theorem part_holn : scan (.fork initial deck) 14 f_holn 4 14247 8523 = true := by decide +kernel
theorem part_holo : scan (.fork initial deck) 14 f_holo 4 15247 8524 = true := by decide +kernel
theorem part_hol : scan (.fork initial deck) 15 f_hol 3 1247 851 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_holf
  · apply takeCell
    · decide +kernel
    · exact part_holg
  · apply takeCell
    · decide +kernel
    · exact part_holh
  · apply takeCell
    · decide +kernel
    · exact part_holi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_holk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_holm
  · apply takeCell
    · decide +kernel
    · exact part_holn
  · apply takeCell
    · decide +kernel
    · exact part_holo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_homf : scan (.fork initial deck) 14 f_homf 4 6347 8525 = true := by decide +kernel
theorem part_homg : scan (.fork initial deck) 14 f_homg 4 7347 8526 = true := by decide +kernel
theorem part_homj : scan (.fork initial deck) 14 f_homj 4 10347 8529 = true := by decide +kernel
theorem part_homk : scan (.fork initial deck) 14 f_homk 4 11347 8530 = true := by decide +kernel
theorem part_homl : scan (.fork initial deck) 14 f_homl 4 12347 8531 = true := by decide +kernel
theorem part_homn : scan (.fork initial deck) 14 f_homn 4 14347 8533 = true := by decide +kernel
theorem part_homo : scan (.fork initial deck) 14 f_homo 4 15347 8534 = true := by decide +kernel
theorem part_homp : scan (.fork initial deck) 14 f_homp 4 16347 8535 = true := by decide +kernel
theorem part_hom : scan (.fork initial deck) 15 f_hom 3 1347 852 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_homf
  · apply takeCell
    · decide +kernel
    · exact part_homg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_homj
  · apply takeCell
    · decide +kernel
    · exact part_homk
  · apply takeCell
    · decide +kernel
    · exact part_homl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_homn
  · apply takeCell
    · decide +kernel
    · exact part_homo
  · apply takeCell
    · decide +kernel
    · exact part_homp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_honf : scan (.fork initial deck) 14 f_honf 4 6447 8535 = true := by decide +kernel
theorem part_hong : scan (.fork initial deck) 14 f_hong 4 7447 8536 = true := by decide +kernel
theorem part_honh : scan (.fork initial deck) 14 f_honh 4 8447 8537 = true := by decide +kernel
theorem part_honj : scan (.fork initial deck) 14 f_honj 4 10447 8539 = true := by decide +kernel
theorem part_honn : scan (.fork initial deck) 14 f_honn 4 14447 8543 = true := by decide +kernel
theorem part_hono : scan (.fork initial deck) 14 f_hono 4 15447 8544 = true := by decide +kernel
theorem part_hon : scan (.fork initial deck) 15 f_hon 3 1447 853 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_honf
  · apply takeCell
    · decide +kernel
    · exact part_hong
  · apply takeCell
    · decide +kernel
    · exact part_honh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_honj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_honn
  · apply takeCell
    · decide +kernel
    · exact part_hono
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hooh : scan (.fork initial deck) 14 f_hooh 4 8547 8547 = true := by decide +kernel
theorem part_hooj : scan (.fork initial deck) 14 f_hooj 4 10547 8549 = true := by decide +kernel
theorem part_hook : scan (.fork initial deck) 14 f_hook 4 11547 8550 = true := by decide +kernel
theorem part_hoooh : scan (.fork initial deck) 13 f_hoooh 5 85547 85547 = true := by decide +kernel
theorem part_hoook : scan (.fork initial deck) 13 f_hoook 5 115547 85550 = true := by decide +kernel
theorem part_hoool : scan (.fork initial deck) 13 f_hoool 5 125547 85551 = true := by decide +kernel
theorem part_hoooo : scan (.fork initial deck) 13 f_hoooo 5 155547 85554 = true := by decide +kernel
theorem part_hooop : scan (.fork initial deck) 13 f_hooop 5 165547 85555 = true := by decide +kernel
theorem part_hoooq : scan (.fork initial deck) 13 f_hoooq 5 175547 85556 = true := by decide +kernel
theorem part_hooo : scan (.fork initial deck) 14 f_hooo 4 15547 8554 = true := by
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
    · exact part_hoooh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoook
  · apply takeCell
    · decide +kernel
    · exact part_hoool
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoooo
  · apply takeCell
    · decide +kernel
    · exact part_hooop
  · apply takeCell
    · decide +kernel
    · exact part_hoooq
  · decide +kernel
  · decide +kernel

theorem part_hoop : scan (.fork initial deck) 14 f_hoop 4 16547 8555 = true := by decide +kernel
theorem part_hooq : scan (.fork initial deck) 14 f_hooq 4 17547 8556 = true := by decide +kernel
theorem part_hoo : scan (.fork initial deck) 15 f_hoo 3 1547 854 = true := by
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
    · exact part_hooh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hooj
  · apply takeCell
    · decide +kernel
    · exact part_hook
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hooo
  · apply takeCell
    · decide +kernel
    · exact part_hoop
  · apply takeCell
    · decide +kernel
    · exact part_hooq
  · decide +kernel
  · decide +kernel

theorem part_hopi : scan (.fork initial deck) 14 f_hopi 4 9647 8558 = true := by decide +kernel
theorem part_hopj : scan (.fork initial deck) 14 f_hopj 4 10647 8559 = true := by decide +kernel
theorem part_hopk : scan (.fork initial deck) 14 f_hopk 4 11647 8560 = true := by decide +kernel
theorem part_hopl : scan (.fork initial deck) 14 f_hopl 4 12647 8561 = true := by decide +kernel
theorem part_hopm : scan (.fork initial deck) 14 f_hopm 4 13647 8562 = true := by decide +kernel
theorem part_hopn : scan (.fork initial deck) 14 f_hopn 4 14647 8563 = true := by decide +kernel
theorem part_hopo : scan (.fork initial deck) 14 f_hopo 4 15647 8564 = true := by decide +kernel
theorem part_hopp : scan (.fork initial deck) 14 f_hopp 4 16647 8565 = true := by decide +kernel
theorem part_hopq : scan (.fork initial deck) 14 f_hopq 4 17647 8566 = true := by decide +kernel
theorem part_hopr : scan (.fork initial deck) 14 f_hopr 4 18647 8567 = true := by decide +kernel
theorem part_hop : scan (.fork initial deck) 15 f_hop 3 1647 855 = true := by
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
    · exact part_hopi
  · apply takeCell
    · decide +kernel
    · exact part_hopj
  · apply takeCell
    · decide +kernel
    · exact part_hopk
  · apply takeCell
    · decide +kernel
    · exact part_hopl
  · apply takeCell
    · decide +kernel
    · exact part_hopm
  · apply takeCell
    · decide +kernel
    · exact part_hopn
  · apply takeCell
    · decide +kernel
    · exact part_hopo
  · apply takeCell
    · decide +kernel
    · exact part_hopp
  · apply takeCell
    · decide +kernel
    · exact part_hopq
  · apply takeCell
    · decide +kernel
    · exact part_hopr
  · decide +kernel

theorem part_hoqj : scan (.fork initial deck) 14 f_hoqj 4 10747 8569 = true := by decide +kernel
theorem part_hoqk : scan (.fork initial deck) 14 f_hoqk 4 11747 8570 = true := by decide +kernel
theorem part_hoql : scan (.fork initial deck) 14 f_hoql 4 12747 8571 = true := by decide +kernel
theorem part_hoqm : scan (.fork initial deck) 14 f_hoqm 4 13747 8572 = true := by decide +kernel
theorem part_hoqo : scan (.fork initial deck) 14 f_hoqo 4 15747 8574 = true := by decide +kernel
theorem part_hoqp : scan (.fork initial deck) 14 f_hoqp 4 16747 8575 = true := by decide +kernel
theorem part_hoqr : scan (.fork initial deck) 14 f_hoqr 4 18747 8577 = true := by decide +kernel
theorem part_hoqs : scan (.fork initial deck) 14 f_hoqs 4 19747 8578 = true := by decide +kernel
theorem part_hoq : scan (.fork initial deck) 15 f_hoq 3 1747 856 = true := by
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
    · exact part_hoqj
  · apply takeCell
    · decide +kernel
    · exact part_hoqk
  · apply takeCell
    · decide +kernel
    · exact part_hoql
  · apply takeCell
    · decide +kernel
    · exact part_hoqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoqo
  · apply takeCell
    · decide +kernel
    · exact part_hoqp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hoqr
  · apply takeCell
    · decide +kernel
    · exact part_hoqs

theorem part_ho : scan (.fork initial deck) 16 f_ho 2 147 84 = true := by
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
    · exact part_hog
  · apply takeCell
    · decide +kernel
    · exact part_hoh
  · apply takeCell
    · decide +kernel
    · exact part_hoi
  · apply takeCell
    · decide +kernel
    · exact part_hoj
  · apply takeCell
    · decide +kernel
    · exact part_hok
  · apply takeCell
    · decide +kernel
    · exact part_hol
  · apply takeCell
    · decide +kernel
    · exact part_hom
  · apply takeCell
    · decide +kernel
    · exact part_hon
  · apply takeCell
    · decide +kernel
    · exact part_hoo
  · apply takeCell
    · decide +kernel
    · exact part_hop
  · apply takeCell
    · decide +kernel
    · exact part_hoq
  · decide +kernel
  · decide +kernel

theorem part_hphk : scan (.fork initial deck) 14 f_hphk 4 10857 8580 = true := by decide +kernel
theorem part_hphm : scan (.fork initial deck) 14 f_hphm 4 12857 8582 = true := by decide +kernel
theorem part_hphq : scan (.fork initial deck) 14 f_hphq 4 16857 8586 = true := by decide +kernel
theorem part_hphr : scan (.fork initial deck) 14 f_hphr 4 17857 8587 = true := by decide +kernel
theorem part_hphs : scan (.fork initial deck) 14 f_hphs 4 18857 8588 = true := by decide +kernel
theorem part_hph : scan (.fork initial deck) 15 f_hph 3 857 857 = true := by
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
    · exact part_hphk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hphm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hphq
  · apply takeCell
    · decide +kernel
    · exact part_hphr
  · apply takeCell
    · decide +kernel
    · exact part_hphs

theorem part_hpia : scan (.fork initial deck) 14 f_hpia 4 957 8580 = true := by decide +kernel
theorem part_hpid : scan (.fork initial deck) 14 f_hpid 4 3957 8583 = true := by decide +kernel
theorem part_hpie : scan (.fork initial deck) 14 f_hpie 4 4957 8584 = true := by decide +kernel
theorem part_hpif : scan (.fork initial deck) 14 f_hpif 4 5957 8585 = true := by decide +kernel
theorem part_hpig : scan (.fork initial deck) 14 f_hpig 4 6957 8586 = true := by decide +kernel
theorem part_hpih : scan (.fork initial deck) 14 f_hpih 4 7957 8587 = true := by decide +kernel
theorem part_hpii : scan (.fork initial deck) 14 f_hpii 4 8957 8588 = true := by decide +kernel
theorem part_hpi : scan (.fork initial deck) 15 f_hpi 3 957 858 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_hpia
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpid
  · apply takeCell
    · decide +kernel
    · exact part_hpie
  · apply takeCell
    · decide +kernel
    · exact part_hpif
  · apply takeCell
    · decide +kernel
    · exact part_hpig
  · apply takeCell
    · decide +kernel
    · exact part_hpih
  · apply takeCell
    · decide +kernel
    · exact part_hpii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpjc : scan (.fork initial deck) 14 f_hpjc 4 3057 8592 = true := by decide +kernel
theorem part_hpjdkl : scan (.fork initial deck) 12 f_hpjdkl 6 1204057 859411 = true := by decide +kernel
theorem part_hpjdkm : scan (.fork initial deck) 12 f_hpjdkm 6 1304057 859412 = true := by decide +kernel
theorem part_hpjdk : scan (.fork initial deck) 13 f_hpjdk 5 104057 85940 = true := by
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
    · exact part_hpjdkl
  · apply takeCell
    · decide +kernel
    · exact part_hpjdkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpjd : scan (.fork initial deck) 14 f_hpjd 4 4057 8593 = true := by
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
    · exact part_hpjdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpje : scan (.fork initial deck) 14 f_hpje 4 5057 8594 = true := by decide +kernel
theorem part_hpjg : scan (.fork initial deck) 14 f_hpjg 4 7057 8596 = true := by decide +kernel
theorem part_hpjh : scan (.fork initial deck) 14 f_hpjh 4 8057 8597 = true := by decide +kernel
theorem part_hpjj : scan (.fork initial deck) 14 f_hpjj 4 10057 8599 = true := by decide +kernel
theorem part_hpjk : scan (.fork initial deck) 14 f_hpjk 4 11057 8600 = true := by decide +kernel
theorem part_hpjl : scan (.fork initial deck) 14 f_hpjl 4 12057 8601 = true := by decide +kernel
theorem part_hpj : scan (.fork initial deck) 15 f_hpj 3 1057 859 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpjc
  · apply takeCell
    · decide +kernel
    · exact part_hpjd
  · apply takeCell
    · decide +kernel
    · exact part_hpje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpjg
  · apply takeCell
    · decide +kernel
    · exact part_hpjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpjj
  · apply takeCell
    · decide +kernel
    · exact part_hpjk
  · apply takeCell
    · decide +kernel
    · exact part_hpjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpkc : scan (.fork initial deck) 14 f_hpkc 4 3157 8602 = true := by decide +kernel
theorem part_hpkd : scan (.fork initial deck) 14 f_hpkd 4 4157 8603 = true := by decide +kernel
theorem part_hpke : scan (.fork initial deck) 14 f_hpke 4 5157 8604 = true := by decide +kernel
theorem part_hpkf : scan (.fork initial deck) 14 f_hpkf 4 6157 8605 = true := by decide +kernel
theorem part_hpkg : scan (.fork initial deck) 14 f_hpkg 4 7157 8606 = true := by decide +kernel
theorem part_hpkh : scan (.fork initial deck) 14 f_hpkh 4 8157 8607 = true := by decide +kernel
theorem part_hpkj : scan (.fork initial deck) 14 f_hpkj 4 10157 8609 = true := by decide +kernel
theorem part_hpkk : scan (.fork initial deck) 14 f_hpkk 4 11157 8610 = true := by decide +kernel
theorem part_hpkm : scan (.fork initial deck) 14 f_hpkm 4 13157 8612 = true := by decide +kernel
theorem part_hpk : scan (.fork initial deck) 15 f_hpk 3 1157 860 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpkc
  · apply takeCell
    · decide +kernel
    · exact part_hpkd
  · apply takeCell
    · decide +kernel
    · exact part_hpke
  · apply takeCell
    · decide +kernel
    · exact part_hpkf
  · apply takeCell
    · decide +kernel
    · exact part_hpkg
  · apply takeCell
    · decide +kernel
    · exact part_hpkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpkj
  · apply takeCell
    · decide +kernel
    · exact part_hpkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpld : scan (.fork initial deck) 14 f_hpld 4 4257 8613 = true := by decide +kernel
theorem part_hple : scan (.fork initial deck) 14 f_hple 4 5257 8614 = true := by decide +kernel
theorem part_hplf : scan (.fork initial deck) 14 f_hplf 4 6257 8615 = true := by decide +kernel
theorem part_hplk : scan (.fork initial deck) 14 f_hplk 4 11257 8620 = true := by decide +kernel
theorem part_hpll : scan (.fork initial deck) 14 f_hpll 4 12257 8621 = true := by decide +kernel
theorem part_hpl : scan (.fork initial deck) 15 f_hpl 3 1257 861 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpld
  · apply takeCell
    · decide +kernel
    · exact part_hple
  · apply takeCell
    · decide +kernel
    · exact part_hplf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hplk
  · apply takeCell
    · decide +kernel
    · exact part_hpll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpmf : scan (.fork initial deck) 14 f_hpmf 4 6357 8625 = true := by decide +kernel
theorem part_hpmg : scan (.fork initial deck) 14 f_hpmg 4 7357 8626 = true := by decide +kernel
theorem part_hpmh : scan (.fork initial deck) 14 f_hpmh 4 8357 8627 = true := by decide +kernel
theorem part_hpmi : scan (.fork initial deck) 14 f_hpmi 4 9357 8628 = true := by decide +kernel
theorem part_hpmj : scan (.fork initial deck) 14 f_hpmj 4 10357 8629 = true := by decide +kernel
theorem part_hpmk : scan (.fork initial deck) 14 f_hpmk 4 11357 8630 = true := by decide +kernel
theorem part_hpmm : scan (.fork initial deck) 14 f_hpmm 4 13357 8632 = true := by decide +kernel
theorem part_hpmn : scan (.fork initial deck) 14 f_hpmn 4 14357 8633 = true := by decide +kernel
theorem part_hpm : scan (.fork initial deck) 15 f_hpm 3 1357 862 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpmf
  · apply takeCell
    · decide +kernel
    · exact part_hpmg
  · apply takeCell
    · decide +kernel
    · exact part_hpmh
  · apply takeCell
    · decide +kernel
    · exact part_hpmi
  · apply takeCell
    · decide +kernel
    · exact part_hpmj
  · apply takeCell
    · decide +kernel
    · exact part_hpmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpmm
  · apply takeCell
    · decide +kernel
    · exact part_hpmn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpn : scan (.fork initial deck) 15 f_hpn 3 1457 863 = true := by decide +kernel
theorem part_hpof : scan (.fork initial deck) 14 f_hpof 4 6557 8645 = true := by decide +kernel
theorem part_hpog : scan (.fork initial deck) 14 f_hpog 4 7557 8646 = true := by decide +kernel
theorem part_hpoh : scan (.fork initial deck) 14 f_hpoh 4 8557 8647 = true := by decide +kernel
theorem part_hpoi : scan (.fork initial deck) 14 f_hpoi 4 9557 8648 = true := by decide +kernel
theorem part_hpoj : scan (.fork initial deck) 14 f_hpoj 4 10557 8649 = true := by decide +kernel
theorem part_hpok : scan (.fork initial deck) 14 f_hpok 4 11557 8650 = true := by decide +kernel
theorem part_hpol : scan (.fork initial deck) 14 f_hpol 4 12557 8651 = true := by decide +kernel
theorem part_hpom : scan (.fork initial deck) 14 f_hpom 4 13557 8652 = true := by decide +kernel
theorem part_hpon : scan (.fork initial deck) 14 f_hpon 4 14557 8653 = true := by decide +kernel
theorem part_hpoo : scan (.fork initial deck) 14 f_hpoo 4 15557 8654 = true := by decide +kernel
theorem part_hpop : scan (.fork initial deck) 14 f_hpop 4 16557 8655 = true := by decide +kernel
theorem part_hpoq : scan (.fork initial deck) 14 f_hpoq 4 17557 8656 = true := by decide +kernel
theorem part_hpo : scan (.fork initial deck) 15 f_hpo 3 1557 864 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hpof
  · apply takeCell
    · decide +kernel
    · exact part_hpog
  · apply takeCell
    · decide +kernel
    · exact part_hpoh
  · apply takeCell
    · decide +kernel
    · exact part_hpoi
  · apply takeCell
    · decide +kernel
    · exact part_hpoj
  · apply takeCell
    · decide +kernel
    · exact part_hpok
  · apply takeCell
    · decide +kernel
    · exact part_hpol
  · apply takeCell
    · decide +kernel
    · exact part_hpom
  · apply takeCell
    · decide +kernel
    · exact part_hpon
  · apply takeCell
    · decide +kernel
    · exact part_hpoo
  · apply takeCell
    · decide +kernel
    · exact part_hpop
  · apply takeCell
    · decide +kernel
    · exact part_hpoq
  · decide +kernel
  · decide +kernel

theorem part_hppj : scan (.fork initial deck) 14 f_hppj 4 10657 8659 = true := by decide +kernel
theorem part_hppk : scan (.fork initial deck) 14 f_hppk 4 11657 8660 = true := by decide +kernel
theorem part_hppl : scan (.fork initial deck) 14 f_hppl 4 12657 8661 = true := by decide +kernel
theorem part_hppm : scan (.fork initial deck) 14 f_hppm 4 13657 8662 = true := by decide +kernel
theorem part_hppn : scan (.fork initial deck) 14 f_hppn 4 14657 8663 = true := by decide +kernel
theorem part_hppo : scan (.fork initial deck) 14 f_hppo 4 15657 8664 = true := by decide +kernel
theorem part_hppp : scan (.fork initial deck) 14 f_hppp 4 16657 8665 = true := by decide +kernel
theorem part_hpp : scan (.fork initial deck) 15 f_hpp 3 1657 865 = true := by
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
    · exact part_hppj
  · apply takeCell
    · decide +kernel
    · exact part_hppk
  · apply takeCell
    · decide +kernel
    · exact part_hppl
  · apply takeCell
    · decide +kernel
    · exact part_hppm
  · apply takeCell
    · decide +kernel
    · exact part_hppn
  · apply takeCell
    · decide +kernel
    · exact part_hppo
  · apply takeCell
    · decide +kernel
    · exact part_hppp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hpqi : scan (.fork initial deck) 14 f_hpqi 4 9757 8668 = true := by decide +kernel
theorem part_hpqj : scan (.fork initial deck) 14 f_hpqj 4 10757 8669 = true := by decide +kernel
theorem part_hpqk : scan (.fork initial deck) 14 f_hpqk 4 11757 8670 = true := by decide +kernel
theorem part_hpql : scan (.fork initial deck) 14 f_hpql 4 12757 8671 = true := by decide +kernel
theorem part_hpqm : scan (.fork initial deck) 14 f_hpqm 4 13757 8672 = true := by decide +kernel
theorem part_hpqn : scan (.fork initial deck) 14 f_hpqn 4 14757 8673 = true := by decide +kernel
theorem part_hpqo : scan (.fork initial deck) 14 f_hpqo 4 15757 8674 = true := by decide +kernel
theorem part_hpqp : scan (.fork initial deck) 14 f_hpqp 4 16757 8675 = true := by decide +kernel
theorem part_hpqq : scan (.fork initial deck) 14 f_hpqq 4 17757 8676 = true := by decide +kernel
theorem part_hpqr : scan (.fork initial deck) 14 f_hpqr 4 18757 8677 = true := by decide +kernel
theorem part_hpq : scan (.fork initial deck) 15 f_hpq 3 1757 866 = true := by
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
    · exact part_hpqi
  · apply takeCell
    · decide +kernel
    · exact part_hpqj
  · apply takeCell
    · decide +kernel
    · exact part_hpqk
  · apply takeCell
    · decide +kernel
    · exact part_hpql
  · apply takeCell
    · decide +kernel
    · exact part_hpqm
  · apply takeCell
    · decide +kernel
    · exact part_hpqn
  · apply takeCell
    · decide +kernel
    · exact part_hpqo
  · apply takeCell
    · decide +kernel
    · exact part_hpqp
  · apply takeCell
    · decide +kernel
    · exact part_hpqq
  · apply takeCell
    · decide +kernel
    · exact part_hpqr
  · decide +kernel

theorem part_hpr : scan (.fork initial deck) 15 f_hpr 3 1857 867 = true := by decide +kernel
theorem part_hp : scan (.fork initial deck) 16 f_hp 2 157 85 = true := by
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
    · exact part_hph
  · apply takeCell
    · decide +kernel
    · exact part_hpi
  · apply takeCell
    · decide +kernel
    · exact part_hpj
  · apply takeCell
    · decide +kernel
    · exact part_hpk
  · apply takeCell
    · decide +kernel
    · exact part_hpl
  · apply takeCell
    · decide +kernel
    · exact part_hpm
  · apply takeCell
    · decide +kernel
    · exact part_hpn
  · apply takeCell
    · decide +kernel
    · exact part_hpo
  · apply takeCell
    · decide +kernel
    · exact part_hpp
  · apply takeCell
    · decide +kernel
    · exact part_hpq
  · apply takeCell
    · decide +kernel
    · exact part_hpr
  · decide +kernel

theorem part_hqi : scan (.fork initial deck) 15 f_hqi 3 967 868 = true := by decide +kernel
theorem part_hqjb : scan (.fork initial deck) 14 f_hqjb 4 2067 8691 = true := by decide +kernel
theorem part_hqjc : scan (.fork initial deck) 14 f_hqjc 4 3067 8692 = true := by decide +kernel
theorem part_hqjd : scan (.fork initial deck) 14 f_hqjd 4 4067 8693 = true := by decide +kernel
theorem part_hqje : scan (.fork initial deck) 14 f_hqje 4 5067 8694 = true := by decide +kernel
theorem part_hqjf : scan (.fork initial deck) 14 f_hqjf 4 6067 8695 = true := by decide +kernel
theorem part_hqjg : scan (.fork initial deck) 14 f_hqjg 4 7067 8696 = true := by decide +kernel
theorem part_hqjh : scan (.fork initial deck) 14 f_hqjh 4 8067 8697 = true := by decide +kernel
theorem part_hqji : scan (.fork initial deck) 14 f_hqji 4 9067 8698 = true := by decide +kernel
theorem part_hqjj : scan (.fork initial deck) 14 f_hqjj 4 10067 8699 = true := by decide +kernel
theorem part_hqj : scan (.fork initial deck) 15 f_hqj 3 1067 869 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqjb
  · apply takeCell
    · decide +kernel
    · exact part_hqjc
  · apply takeCell
    · decide +kernel
    · exact part_hqjd
  · apply takeCell
    · decide +kernel
    · exact part_hqje
  · apply takeCell
    · decide +kernel
    · exact part_hqjf
  · apply takeCell
    · decide +kernel
    · exact part_hqjg
  · apply takeCell
    · decide +kernel
    · exact part_hqjh
  · apply takeCell
    · decide +kernel
    · exact part_hqji
  · apply takeCell
    · decide +kernel
    · exact part_hqjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqkc : scan (.fork initial deck) 14 f_hqkc 4 3167 8702 = true := by decide +kernel
theorem part_hqkd : scan (.fork initial deck) 14 f_hqkd 4 4167 8703 = true := by decide +kernel
theorem part_hqke : scan (.fork initial deck) 14 f_hqke 4 5167 8704 = true := by decide +kernel
theorem part_hqkf : scan (.fork initial deck) 14 f_hqkf 4 6167 8705 = true := by decide +kernel
theorem part_hqkg : scan (.fork initial deck) 14 f_hqkg 4 7167 8706 = true := by decide +kernel
theorem part_hqki : scan (.fork initial deck) 14 f_hqki 4 9167 8708 = true := by decide +kernel
theorem part_hqkk : scan (.fork initial deck) 14 f_hqkk 4 11167 8710 = true := by decide +kernel
theorem part_hqk : scan (.fork initial deck) 15 f_hqk 3 1167 870 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqkc
  · apply takeCell
    · decide +kernel
    · exact part_hqkd
  · apply takeCell
    · decide +kernel
    · exact part_hqke
  · apply takeCell
    · decide +kernel
    · exact part_hqkf
  · apply takeCell
    · decide +kernel
    · exact part_hqkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqlc : scan (.fork initial deck) 14 f_hqlc 4 3267 8712 = true := by decide +kernel
theorem part_hqld : scan (.fork initial deck) 14 f_hqld 4 4267 8713 = true := by decide +kernel
theorem part_hqlf : scan (.fork initial deck) 14 f_hqlf 4 6267 8715 = true := by decide +kernel
theorem part_hqlg : scan (.fork initial deck) 14 f_hqlg 4 7267 8716 = true := by decide +kernel
theorem part_hqlh : scan (.fork initial deck) 14 f_hqlh 4 8267 8717 = true := by decide +kernel
theorem part_hqligg : scan (.fork initial deck) 12 f_hqligg 6 669267 871866 = true := by decide +kernel
theorem part_hqligh : scan (.fork initial deck) 12 f_hqligh 6 769267 871867 = true := by decide +kernel
theorem part_hqlig : scan (.fork initial deck) 13 f_hqlig 5 69267 87186 = true := by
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
    · exact part_hqligg
  · apply takeCell
    · decide +kernel
    · exact part_hqligh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqli : scan (.fork initial deck) 14 f_hqli 4 9267 8718 = true := by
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
    · exact part_hqlig
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqlj : scan (.fork initial deck) 14 f_hqlj 4 10267 8719 = true := by decide +kernel
theorem part_hql : scan (.fork initial deck) 15 f_hql 3 1267 871 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqlc
  · apply takeCell
    · decide +kernel
    · exact part_hqld
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqlf
  · apply takeCell
    · decide +kernel
    · exact part_hqlg
  · apply takeCell
    · decide +kernel
    · exact part_hqlh
  · apply takeCell
    · decide +kernel
    · exact part_hqli
  · apply takeCell
    · decide +kernel
    · exact part_hqlj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqme : scan (.fork initial deck) 14 f_hqme 4 5367 8724 = true := by decide +kernel
theorem part_hqmg : scan (.fork initial deck) 14 f_hqmg 4 7367 8726 = true := by decide +kernel
theorem part_hqmj : scan (.fork initial deck) 14 f_hqmj 4 10367 8729 = true := by decide +kernel
theorem part_hqmk : scan (.fork initial deck) 14 f_hqmk 4 11367 8730 = true := by decide +kernel
theorem part_hqmm : scan (.fork initial deck) 14 f_hqmm 4 13367 8732 = true := by decide +kernel
theorem part_hqm : scan (.fork initial deck) 15 f_hqm 3 1367 872 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqmg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqmj
  · apply takeCell
    · decide +kernel
    · exact part_hqmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqne : scan (.fork initial deck) 14 f_hqne 4 5467 8734 = true := by decide +kernel
theorem part_hqnf : scan (.fork initial deck) 14 f_hqnf 4 6467 8735 = true := by decide +kernel
theorem part_hqng : scan (.fork initial deck) 14 f_hqng 4 7467 8736 = true := by decide +kernel
theorem part_hqnh : scan (.fork initial deck) 14 f_hqnh 4 8467 8737 = true := by decide +kernel
theorem part_hqni : scan (.fork initial deck) 14 f_hqni 4 9467 8738 = true := by decide +kernel
theorem part_hqnk : scan (.fork initial deck) 14 f_hqnk 4 11467 8740 = true := by decide +kernel
theorem part_hqnn : scan (.fork initial deck) 14 f_hqnn 4 14467 8743 = true := by decide +kernel
theorem part_hqn : scan (.fork initial deck) 15 f_hqn 3 1467 873 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqne
  · apply takeCell
    · decide +kernel
    · exact part_hqnf
  · apply takeCell
    · decide +kernel
    · exact part_hqng
  · apply takeCell
    · decide +kernel
    · exact part_hqnh
  · apply takeCell
    · decide +kernel
    · exact part_hqni
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqnk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqof : scan (.fork initial deck) 14 f_hqof 4 6567 8745 = true := by decide +kernel
theorem part_hqog : scan (.fork initial deck) 14 f_hqog 4 7567 8746 = true := by decide +kernel
theorem part_hqoh : scan (.fork initial deck) 14 f_hqoh 4 8567 8747 = true := by decide +kernel
theorem part_hqoi : scan (.fork initial deck) 14 f_hqoi 4 9567 8748 = true := by decide +kernel
theorem part_hqoj : scan (.fork initial deck) 14 f_hqoj 4 10567 8749 = true := by decide +kernel
theorem part_hqok : scan (.fork initial deck) 14 f_hqok 4 11567 8750 = true := by decide +kernel
theorem part_hqol : scan (.fork initial deck) 14 f_hqol 4 12567 8751 = true := by decide +kernel
theorem part_hqom : scan (.fork initial deck) 14 f_hqom 4 13567 8752 = true := by decide +kernel
theorem part_hqon : scan (.fork initial deck) 14 f_hqon 4 14567 8753 = true := by decide +kernel
theorem part_hqop : scan (.fork initial deck) 14 f_hqop 4 16567 8755 = true := by decide +kernel
theorem part_hqo : scan (.fork initial deck) 15 f_hqo 3 1567 874 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqof
  · apply takeCell
    · decide +kernel
    · exact part_hqog
  · apply takeCell
    · decide +kernel
    · exact part_hqoh
  · apply takeCell
    · decide +kernel
    · exact part_hqoi
  · apply takeCell
    · decide +kernel
    · exact part_hqoj
  · apply takeCell
    · decide +kernel
    · exact part_hqok
  · apply takeCell
    · decide +kernel
    · exact part_hqol
  · apply takeCell
    · decide +kernel
    · exact part_hqom
  · apply takeCell
    · decide +kernel
    · exact part_hqon
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqop
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqpf : scan (.fork initial deck) 14 f_hqpf 4 6667 8755 = true := by decide +kernel
theorem part_hqph : scan (.fork initial deck) 14 f_hqph 4 8667 8757 = true := by decide +kernel
theorem part_hqpj : scan (.fork initial deck) 14 f_hqpj 4 10667 8759 = true := by decide +kernel
theorem part_hqpl : scan (.fork initial deck) 14 f_hqpl 4 12667 8761 = true := by decide +kernel
theorem part_hqpm : scan (.fork initial deck) 14 f_hqpm 4 13667 8762 = true := by decide +kernel
theorem part_hqpn : scan (.fork initial deck) 14 f_hqpn 4 14667 8763 = true := by decide +kernel
theorem part_hqpo : scan (.fork initial deck) 14 f_hqpo 4 15667 8764 = true := by decide +kernel
theorem part_hqp : scan (.fork initial deck) 15 f_hqp 3 1667 875 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqpf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqpl
  · apply takeCell
    · decide +kernel
    · exact part_hqpm
  · apply takeCell
    · decide +kernel
    · exact part_hqpn
  · apply takeCell
    · decide +kernel
    · exact part_hqpo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_hqqj : scan (.fork initial deck) 14 f_hqqj 4 10767 8769 = true := by decide +kernel
theorem part_hqqk : scan (.fork initial deck) 14 f_hqqk 4 11767 8770 = true := by decide +kernel
theorem part_hqql : scan (.fork initial deck) 14 f_hqql 4 12767 8771 = true := by decide +kernel
theorem part_hqqo : scan (.fork initial deck) 14 f_hqqo 4 15767 8774 = true := by decide +kernel
theorem part_hqqq : scan (.fork initial deck) 14 f_hqqq 4 17767 8776 = true := by decide +kernel
theorem part_hqq : scan (.fork initial deck) 15 f_hqq 3 1767 876 = true := by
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
    · exact part_hqqj
  · apply takeCell
    · decide +kernel
    · exact part_hqqk
  · apply takeCell
    · decide +kernel
    · exact part_hqql
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqqq
  · decide +kernel
  · decide +kernel

theorem part_hqr : scan (.fork initial deck) 15 f_hqr 3 1867 877 = true := by decide +kernel
theorem part_hqsj : scan (.fork initial deck) 14 f_hqsj 4 10967 8789 = true := by decide +kernel
theorem part_hqsk : scan (.fork initial deck) 14 f_hqsk 4 11967 8790 = true := by decide +kernel
theorem part_hqsm : scan (.fork initial deck) 14 f_hqsm 4 13967 8792 = true := by decide +kernel
theorem part_hqso : scan (.fork initial deck) 14 f_hqso 4 15967 8794 = true := by decide +kernel
theorem part_hqsq : scan (.fork initial deck) 14 f_hqsq 4 17967 8796 = true := by decide +kernel
theorem part_hqs : scan (.fork initial deck) 15 f_hqs 3 1967 878 = true := by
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
    · exact part_hqsj
  · apply takeCell
    · decide +kernel
    · exact part_hqsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_hqsq
  · decide +kernel
  · decide +kernel

theorem part_hq : scan (.fork initial deck) 16 f_hq 2 167 86 = true := by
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
    · exact part_hqi
  · apply takeCell
    · decide +kernel
    · exact part_hqj
  · apply takeCell
    · decide +kernel
    · exact part_hqk
  · apply takeCell
    · decide +kernel
    · exact part_hql
  · apply takeCell
    · decide +kernel
    · exact part_hqm
  · apply takeCell
    · decide +kernel
    · exact part_hqn
  · apply takeCell
    · decide +kernel
    · exact part_hqo
  · apply takeCell
    · decide +kernel
    · exact part_hqp
  · apply takeCell
    · decide +kernel
    · exact part_hqq
  · apply takeCell
    · decide +kernel
    · exact part_hqr
  · apply takeCell
    · decide +kernel
    · exact part_hqs

theorem part_h : scan (.fork initial deck) 17 f_h 1 7 7 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ha
  · apply takeCell
    · decide +kernel
    · exact part_hb
  · apply takeCell
    · decide +kernel
    · exact part_hc
  · apply takeCell
    · decide +kernel
    · exact part_hd
  · apply takeCell
    · decide +kernel
    · exact part_he
  · apply takeCell
    · decide +kernel
    · exact part_hf
  · apply takeCell
    · decide +kernel
    · exact part_hg
  · apply takeCell
    · decide +kernel
    · exact part_hh
  · apply takeCell
    · decide +kernel
    · exact part_hi
  · apply takeCell
    · decide +kernel
    · exact part_hj
  · apply takeCell
    · decide +kernel
    · exact part_hk
  · apply takeCell
    · decide +kernel
    · exact part_hl
  · apply takeCell
    · decide +kernel
    · exact part_hm
  · apply takeCell
    · decide +kernel
    · exact part_hn
  · apply takeCell
    · decide +kernel
    · exact part_ho
  · apply takeCell
    · decide +kernel
    · exact part_hp
  · apply takeCell
    · decide +kernel
    · exact part_hq
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Exacts
