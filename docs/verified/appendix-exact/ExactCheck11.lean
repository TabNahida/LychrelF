import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_laa : scan (.fork initial deck) 15 f_laa 3 11 1100 = true := by decide +kernel
theorem part_lae : scan (.fork initial deck) 15 f_lae 3 411 1104 = true := by decide +kernel
theorem part_laf : scan (.fork initial deck) 15 f_laf 3 511 1105 = true := by decide +kernel
theorem part_lag : scan (.fork initial deck) 15 f_lag 3 611 1106 = true := by decide +kernel
theorem part_lah : scan (.fork initial deck) 15 f_lah 3 711 1107 = true := by decide +kernel
theorem part_laj : scan (.fork initial deck) 15 f_laj 3 911 1109 = true := by decide +kernel
theorem part_lak : scan (.fork initial deck) 15 f_lak 3 1011 1110 = true := by decide +kernel
theorem part_lalaa : scan (.fork initial deck) 13 f_lalaa 5 1111 111100 = true := by decide +kernel
theorem part_lalac : scan (.fork initial deck) 13 f_lalac 5 21111 111102 = true := by decide +kernel
theorem part_lalaf : scan (.fork initial deck) 13 f_lalaf 5 51111 111105 = true := by decide +kernel
theorem part_lalal : scan (.fork initial deck) 13 f_lalal 5 111111 111111 = true := by decide +kernel
theorem part_lala : scan (.fork initial deck) 14 f_lala 4 1111 11110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lalaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalac
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalaf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalal
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lalc : scan (.fork initial deck) 14 f_lalc 4 3111 11112 = true := by decide +kernel
theorem part_lale : scan (.fork initial deck) 14 f_lale 4 5111 11114 = true := by decide +kernel
theorem part_lalj : scan (.fork initial deck) 14 f_lalj 4 10111 11119 = true := by decide +kernel
theorem part_lalla : scan (.fork initial deck) 13 f_lalla 5 12111 111210 = true := by decide +kernel
theorem part_lallb : scan (.fork initial deck) 13 f_lallb 5 22111 111211 = true := by decide +kernel
theorem part_lallf : scan (.fork initial deck) 13 f_lallf 5 62111 111215 = true := by decide +kernel
theorem part_lallj : scan (.fork initial deck) 13 f_lallj 5 102111 111219 = true := by decide +kernel
theorem part_lall : scan (.fork initial deck) 14 f_lall 4 12111 11121 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lalla
  · apply takeCell
    · decide +kernel
    · exact part_lallb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lallf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lallj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lalm : scan (.fork initial deck) 14 f_lalm 4 13111 11122 = true := by decide +kernel
theorem part_laln : scan (.fork initial deck) 14 f_laln 4 14111 11123 = true := by decide +kernel
theorem part_lalp : scan (.fork initial deck) 14 f_lalp 4 16111 11125 = true := by decide +kernel
theorem part_lalr : scan (.fork initial deck) 14 f_lalr 4 18111 11127 = true := by decide +kernel
theorem part_lal : scan (.fork initial deck) 15 f_lal 3 1111 1111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lala
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lale
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lall
  · apply takeCell
    · decide +kernel
    · exact part_lalm
  · apply takeCell
    · decide +kernel
    · exact part_laln
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lalr
  · decide +kernel

theorem part_lam : scan (.fork initial deck) 15 f_lam 3 1211 1112 = true := by decide +kernel
theorem part_lane : scan (.fork initial deck) 14 f_lane 4 5311 11134 = true := by decide +kernel
theorem part_lanf : scan (.fork initial deck) 14 f_lanf 4 6311 11135 = true := by decide +kernel
theorem part_lani : scan (.fork initial deck) 14 f_lani 4 9311 11138 = true := by decide +kernel
theorem part_lanj : scan (.fork initial deck) 14 f_lanj 4 10311 11139 = true := by decide +kernel
theorem part_lann : scan (.fork initial deck) 14 f_lann 4 14311 11143 = true := by decide +kernel
theorem part_lanr : scan (.fork initial deck) 14 f_lanr 4 18311 11147 = true := by decide +kernel
theorem part_lans : scan (.fork initial deck) 14 f_lans 4 19311 11148 = true := by decide +kernel
theorem part_lan : scan (.fork initial deck) 15 f_lan 3 1311 1113 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lane
  · apply takeCell
    · decide +kernel
    · exact part_lanf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lani
  · apply takeCell
    · decide +kernel
    · exact part_lanj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lann
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lanr
  · apply takeCell
    · decide +kernel
    · exact part_lans

theorem part_lao : scan (.fork initial deck) 15 f_lao 3 1411 1114 = true := by decide +kernel
theorem part_lap : scan (.fork initial deck) 15 f_lap 3 1511 1115 = true := by decide +kernel
theorem part_laq : scan (.fork initial deck) 15 f_laq 3 1611 1116 = true := by decide +kernel
theorem part_lar : scan (.fork initial deck) 15 f_lar 3 1711 1117 = true := by decide +kernel
theorem part_las : scan (.fork initial deck) 15 f_las 3 1811 1118 = true := by decide +kernel
theorem part_la : scan (.fork initial deck) 16 f_la 2 11 110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_laa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lae
  · apply takeCell
    · decide +kernel
    · exact part_laf
  · apply takeCell
    · decide +kernel
    · exact part_lag
  · apply takeCell
    · decide +kernel
    · exact part_lah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_laj
  · apply takeCell
    · decide +kernel
    · exact part_lak
  · apply takeCell
    · decide +kernel
    · exact part_lal
  · apply takeCell
    · decide +kernel
    · exact part_lam
  · apply takeCell
    · decide +kernel
    · exact part_lan
  · apply takeCell
    · decide +kernel
    · exact part_lao
  · apply takeCell
    · decide +kernel
    · exact part_lap
  · apply takeCell
    · decide +kernel
    · exact part_laq
  · apply takeCell
    · decide +kernel
    · exact part_lar
  · apply takeCell
    · decide +kernel
    · exact part_las

theorem part_lba : scan (.fork initial deck) 15 f_lba 3 21 1110 = true := by decide +kernel
theorem part_lbb : scan (.fork initial deck) 15 f_lbb 3 121 1111 = true := by decide +kernel
theorem part_lbcb : scan (.fork initial deck) 14 f_lbcb 4 1221 11121 = true := by decide +kernel
theorem part_lbcc : scan (.fork initial deck) 14 f_lbcc 4 2221 11122 = true := by decide +kernel
theorem part_lbcf : scan (.fork initial deck) 14 f_lbcf 4 5221 11125 = true := by decide +kernel
theorem part_lbck : scan (.fork initial deck) 14 f_lbck 4 10221 11130 = true := by decide +kernel
theorem part_lbc : scan (.fork initial deck) 15 f_lbc 3 221 1112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbcb
  · apply takeCell
    · decide +kernel
    · exact part_lbcc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbcf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lbd : scan (.fork initial deck) 15 f_lbd 3 321 1113 = true := by decide +kernel
theorem part_lbe : scan (.fork initial deck) 15 f_lbe 3 421 1114 = true := by decide +kernel
theorem part_lbg : scan (.fork initial deck) 15 f_lbg 3 621 1116 = true := by decide +kernel
theorem part_lbi : scan (.fork initial deck) 15 f_lbi 3 821 1118 = true := by decide +kernel
theorem part_lbk : scan (.fork initial deck) 15 f_lbk 3 1021 1120 = true := by decide +kernel
theorem part_lbl : scan (.fork initial deck) 15 f_lbl 3 1121 1121 = true := by decide +kernel
theorem part_lbn : scan (.fork initial deck) 15 f_lbn 3 1321 1123 = true := by decide +kernel
theorem part_lb : scan (.fork initial deck) 16 f_lb 2 21 111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lba
  · apply takeCell
    · decide +kernel
    · exact part_lbb
  · apply takeCell
    · decide +kernel
    · exact part_lbc
  · apply takeCell
    · decide +kernel
    · exact part_lbd
  · apply takeCell
    · decide +kernel
    · exact part_lbe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbk
  · apply takeCell
    · decide +kernel
    · exact part_lbl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lbn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lcb : scan (.fork initial deck) 15 f_lcb 3 131 1121 = true := by decide +kernel
theorem part_lcc : scan (.fork initial deck) 15 f_lcc 3 231 1122 = true := by decide +kernel
theorem part_lch : scan (.fork initial deck) 15 f_lch 3 731 1127 = true := by decide +kernel
theorem part_lcj : scan (.fork initial deck) 15 f_lcj 3 931 1129 = true := by decide +kernel
theorem part_lcl : scan (.fork initial deck) 15 f_lcl 3 1131 1131 = true := by decide +kernel
theorem part_lcn : scan (.fork initial deck) 15 f_lcn 3 1331 1133 = true := by decide +kernel
theorem part_lcq : scan (.fork initial deck) 15 f_lcq 3 1631 1136 = true := by decide +kernel
theorem part_lc : scan (.fork initial deck) 16 f_lc 2 31 112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lcb
  · apply takeCell
    · decide +kernel
    · exact part_lcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lcj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lcl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lcn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lcq
  · decide +kernel
  · decide +kernel

theorem part_lda : scan (.fork initial deck) 15 f_lda 3 41 1130 = true := by decide +kernel
theorem part_ldb : scan (.fork initial deck) 15 f_ldb 3 141 1131 = true := by decide +kernel
theorem part_ldc : scan (.fork initial deck) 15 f_ldc 3 241 1132 = true := by decide +kernel
theorem part_ldd : scan (.fork initial deck) 15 f_ldd 3 341 1133 = true := by decide +kernel
theorem part_lde : scan (.fork initial deck) 15 f_lde 3 441 1134 = true := by decide +kernel
theorem part_ldf : scan (.fork initial deck) 15 f_ldf 3 541 1135 = true := by decide +kernel
theorem part_ldg : scan (.fork initial deck) 15 f_ldg 3 641 1136 = true := by decide +kernel
theorem part_ldi : scan (.fork initial deck) 15 f_ldi 3 841 1138 = true := by decide +kernel
theorem part_ldj : scan (.fork initial deck) 15 f_ldj 3 941 1139 = true := by decide +kernel
theorem part_ldk : scan (.fork initial deck) 15 f_ldk 3 1041 1140 = true := by decide +kernel
theorem part_ldl : scan (.fork initial deck) 15 f_ldl 3 1141 1141 = true := by decide +kernel
theorem part_ldm : scan (.fork initial deck) 15 f_ldm 3 1241 1142 = true := by decide +kernel
theorem part_ld : scan (.fork initial deck) 16 f_ld 2 41 113 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lda
  · apply takeCell
    · decide +kernel
    · exact part_ldb
  · apply takeCell
    · decide +kernel
    · exact part_ldc
  · apply takeCell
    · decide +kernel
    · exact part_ldd
  · apply takeCell
    · decide +kernel
    · exact part_lde
  · apply takeCell
    · decide +kernel
    · exact part_ldf
  · apply takeCell
    · decide +kernel
    · exact part_ldg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ldi
  · apply takeCell
    · decide +kernel
    · exact part_ldj
  · apply takeCell
    · decide +kernel
    · exact part_ldk
  · apply takeCell
    · decide +kernel
    · exact part_ldl
  · apply takeCell
    · decide +kernel
    · exact part_ldm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_leg : scan (.fork initial deck) 15 f_leg 3 651 1146 = true := by decide +kernel
theorem part_lej : scan (.fork initial deck) 15 f_lej 3 951 1149 = true := by decide +kernel
theorem part_leo : scan (.fork initial deck) 15 f_leo 3 1451 1154 = true := by decide +kernel
theorem part_lep : scan (.fork initial deck) 15 f_lep 3 1551 1155 = true := by decide +kernel
theorem part_ler : scan (.fork initial deck) 15 f_ler 3 1751 1157 = true := by decide +kernel
theorem part_les : scan (.fork initial deck) 15 f_les 3 1851 1158 = true := by decide +kernel
theorem part_le : scan (.fork initial deck) 16 f_le 2 51 114 = true := by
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
    · exact part_leg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_leo
  · apply takeCell
    · decide +kernel
    · exact part_lep
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ler
  · apply takeCell
    · decide +kernel
    · exact part_les

theorem part_lfa : scan (.fork initial deck) 15 f_lfa 3 61 1150 = true := by decide +kernel
theorem part_lfb : scan (.fork initial deck) 15 f_lfb 3 161 1151 = true := by decide +kernel
theorem part_lfc : scan (.fork initial deck) 15 f_lfc 3 261 1152 = true := by decide +kernel
theorem part_lfd : scan (.fork initial deck) 15 f_lfd 3 361 1153 = true := by decide +kernel
theorem part_lfe : scan (.fork initial deck) 15 f_lfe 3 461 1154 = true := by decide +kernel
theorem part_lfh : scan (.fork initial deck) 15 f_lfh 3 761 1157 = true := by decide +kernel
theorem part_lfi : scan (.fork initial deck) 15 f_lfi 3 861 1158 = true := by decide +kernel
theorem part_lfkj : scan (.fork initial deck) 14 f_lfkj 4 10061 11609 = true := by decide +kernel
theorem part_lfkk : scan (.fork initial deck) 14 f_lfkk 4 11061 11610 = true := by decide +kernel
theorem part_lfko : scan (.fork initial deck) 14 f_lfko 4 15061 11614 = true := by decide +kernel
theorem part_lfk : scan (.fork initial deck) 15 f_lfk 3 1061 1160 = true := by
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
    · exact part_lfkj
  · apply takeCell
    · decide +kernel
    · exact part_lfkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lfl : scan (.fork initial deck) 15 f_lfl 3 1161 1161 = true := by decide +kernel
theorem part_lfma : scan (.fork initial deck) 14 f_lfma 4 1261 11620 = true := by decide +kernel
theorem part_lfmb : scan (.fork initial deck) 14 f_lfmb 4 2261 11621 = true := by decide +kernel
theorem part_lfme : scan (.fork initial deck) 14 f_lfme 4 5261 11624 = true := by decide +kernel
theorem part_lfmj : scan (.fork initial deck) 14 f_lfmj 4 10261 11629 = true := by decide +kernel
theorem part_lfmk : scan (.fork initial deck) 14 f_lfmk 4 11261 11630 = true := by decide +kernel
theorem part_lfmm : scan (.fork initial deck) 14 f_lfmm 4 13261 11632 = true := by decide +kernel
theorem part_lfmo : scan (.fork initial deck) 14 f_lfmo 4 15261 11634 = true := by decide +kernel
theorem part_lfm : scan (.fork initial deck) 15 f_lfm 3 1261 1162 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lfma
  · apply takeCell
    · decide +kernel
    · exact part_lfmb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfmj
  · apply takeCell
    · decide +kernel
    · exact part_lfmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfmm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lfo : scan (.fork initial deck) 15 f_lfo 3 1461 1164 = true := by decide +kernel
theorem part_lf : scan (.fork initial deck) 16 f_lf 2 61 115 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lfa
  · apply takeCell
    · decide +kernel
    · exact part_lfb
  · apply takeCell
    · decide +kernel
    · exact part_lfc
  · apply takeCell
    · decide +kernel
    · exact part_lfd
  · apply takeCell
    · decide +kernel
    · exact part_lfe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfh
  · apply takeCell
    · decide +kernel
    · exact part_lfi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfk
  · apply takeCell
    · decide +kernel
    · exact part_lfl
  · apply takeCell
    · decide +kernel
    · exact part_lfm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lgd : scan (.fork initial deck) 15 f_lgd 3 371 1163 = true := by decide +kernel
theorem part_lgj : scan (.fork initial deck) 15 f_lgj 3 971 1169 = true := by decide +kernel
theorem part_lgq : scan (.fork initial deck) 15 f_lgq 3 1671 1176 = true := by decide +kernel
theorem part_lgr : scan (.fork initial deck) 15 f_lgr 3 1771 1177 = true := by decide +kernel
theorem part_lg : scan (.fork initial deck) 16 f_lg 2 71 116 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lgd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lgj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lgq
  · apply takeCell
    · decide +kernel
    · exact part_lgr
  · decide +kernel

theorem part_lha : scan (.fork initial deck) 15 f_lha 3 81 1170 = true := by decide +kernel
theorem part_lhb : scan (.fork initial deck) 15 f_lhb 3 181 1171 = true := by decide +kernel
theorem part_lhd : scan (.fork initial deck) 15 f_lhd 3 381 1173 = true := by decide +kernel
theorem part_lhf : scan (.fork initial deck) 15 f_lhf 3 581 1175 = true := by decide +kernel
theorem part_lhg : scan (.fork initial deck) 15 f_lhg 3 681 1176 = true := by decide +kernel
theorem part_lhhj : scan (.fork initial deck) 14 f_lhhj 4 9781 11779 = true := by decide +kernel
theorem part_lhhl : scan (.fork initial deck) 14 f_lhhl 4 11781 11781 = true := by decide +kernel
theorem part_lhhm : scan (.fork initial deck) 14 f_lhhm 4 12781 11782 = true := by decide +kernel
theorem part_lhho : scan (.fork initial deck) 14 f_lhho 4 14781 11784 = true := by decide +kernel
theorem part_lhh : scan (.fork initial deck) 15 f_lhh 3 781 1177 = true := by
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
    · exact part_lhhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhhl
  · apply takeCell
    · decide +kernel
    · exact part_lhhm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lhi : scan (.fork initial deck) 15 f_lhi 3 881 1178 = true := by decide +kernel
theorem part_lhj : scan (.fork initial deck) 15 f_lhj 3 981 1179 = true := by decide +kernel
theorem part_lhkc : scan (.fork initial deck) 14 f_lhkc 4 3081 11802 = true := by decide +kernel
theorem part_lhkj : scan (.fork initial deck) 14 f_lhkj 4 10081 11809 = true := by decide +kernel
theorem part_lhkk : scan (.fork initial deck) 14 f_lhkk 4 11081 11810 = true := by decide +kernel
theorem part_lhk : scan (.fork initial deck) 15 f_lhk 3 1081 1180 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhkj
  · apply takeCell
    · decide +kernel
    · exact part_lhkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lhl : scan (.fork initial deck) 15 f_lhl 3 1181 1181 = true := by decide +kernel
theorem part_lhm : scan (.fork initial deck) 15 f_lhm 3 1281 1182 = true := by decide +kernel
theorem part_lhn : scan (.fork initial deck) 15 f_lhn 3 1381 1183 = true := by decide +kernel
theorem part_lho : scan (.fork initial deck) 15 f_lho 3 1481 1184 = true := by decide +kernel
theorem part_lhp : scan (.fork initial deck) 15 f_lhp 3 1581 1185 = true := by decide +kernel
theorem part_lhqb : scan (.fork initial deck) 14 f_lhqb 4 2681 11861 = true := by decide +kernel
theorem part_lhqc : scan (.fork initial deck) 14 f_lhqc 4 3681 11862 = true := by decide +kernel
theorem part_lhqd : scan (.fork initial deck) 14 f_lhqd 4 4681 11863 = true := by decide +kernel
theorem part_lhqg : scan (.fork initial deck) 14 f_lhqg 4 7681 11866 = true := by decide +kernel
theorem part_lhqh : scan (.fork initial deck) 14 f_lhqh 4 8681 11867 = true := by decide +kernel
theorem part_lhqj : scan (.fork initial deck) 14 f_lhqj 4 10681 11869 = true := by decide +kernel
theorem part_lhqk : scan (.fork initial deck) 14 f_lhqk 4 11681 11870 = true := by decide +kernel
theorem part_lhqm : scan (.fork initial deck) 14 f_lhqm 4 13681 11872 = true := by decide +kernel
theorem part_lhqp : scan (.fork initial deck) 14 f_lhqp 4 16681 11875 = true := by decide +kernel
theorem part_lhqq : scan (.fork initial deck) 14 f_lhqq 4 17681 11876 = true := by decide +kernel
theorem part_lhqs : scan (.fork initial deck) 14 f_lhqs 4 19681 11878 = true := by decide +kernel
theorem part_lhq : scan (.fork initial deck) 15 f_lhq 3 1681 1186 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhqb
  · apply takeCell
    · decide +kernel
    · exact part_lhqc
  · apply takeCell
    · decide +kernel
    · exact part_lhqd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhqg
  · apply takeCell
    · decide +kernel
    · exact part_lhqh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhqj
  · apply takeCell
    · decide +kernel
    · exact part_lhqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhqm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhqp
  · apply takeCell
    · decide +kernel
    · exact part_lhqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhqs

theorem part_lhr : scan (.fork initial deck) 15 f_lhr 3 1781 1187 = true := by decide +kernel
theorem part_lhs : scan (.fork initial deck) 15 f_lhs 3 1881 1188 = true := by decide +kernel
theorem part_lh : scan (.fork initial deck) 16 f_lh 2 81 117 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lha
  · apply takeCell
    · decide +kernel
    · exact part_lhb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lhf
  · apply takeCell
    · decide +kernel
    · exact part_lhg
  · apply takeCell
    · decide +kernel
    · exact part_lhh
  · apply takeCell
    · decide +kernel
    · exact part_lhi
  · apply takeCell
    · decide +kernel
    · exact part_lhj
  · apply takeCell
    · decide +kernel
    · exact part_lhk
  · apply takeCell
    · decide +kernel
    · exact part_lhl
  · apply takeCell
    · decide +kernel
    · exact part_lhm
  · apply takeCell
    · decide +kernel
    · exact part_lhn
  · apply takeCell
    · decide +kernel
    · exact part_lho
  · apply takeCell
    · decide +kernel
    · exact part_lhp
  · apply takeCell
    · decide +kernel
    · exact part_lhq
  · apply takeCell
    · decide +kernel
    · exact part_lhr
  · apply takeCell
    · decide +kernel
    · exact part_lhs

theorem part_lief : scan (.fork initial deck) 14 f_lief 4 5491 11845 = true := by decide +kernel
theorem part_lieg : scan (.fork initial deck) 14 f_lieg 4 6491 11846 = true := by decide +kernel
theorem part_liei : scan (.fork initial deck) 14 f_liei 4 8491 11848 = true := by decide +kernel
theorem part_liej : scan (.fork initial deck) 14 f_liej 4 9491 11849 = true := by decide +kernel
theorem part_lier : scan (.fork initial deck) 14 f_lier 4 17491 11857 = true := by decide +kernel
theorem part_lie : scan (.fork initial deck) 15 f_lie 3 491 1184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lief
  · apply takeCell
    · decide +kernel
    · exact part_lieg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_liei
  · apply takeCell
    · decide +kernel
    · exact part_liej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lier
  · decide +kernel

theorem part_life : scan (.fork initial deck) 14 f_life 4 4591 11854 = true := by decide +kernel
theorem part_lifg : scan (.fork initial deck) 14 f_lifg 4 6591 11856 = true := by decide +kernel
theorem part_lifh : scan (.fork initial deck) 14 f_lifh 4 7591 11857 = true := by decide +kernel
theorem part_lifi : scan (.fork initial deck) 14 f_lifi 4 8591 11858 = true := by decide +kernel
theorem part_lifn : scan (.fork initial deck) 14 f_lifn 4 13591 11863 = true := by decide +kernel
theorem part_lifp : scan (.fork initial deck) 14 f_lifp 4 15591 11865 = true := by decide +kernel
theorem part_lifr : scan (.fork initial deck) 14 f_lifr 4 17591 11867 = true := by decide +kernel
theorem part_lif : scan (.fork initial deck) 15 f_lif 3 591 1185 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_life
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lifg
  · apply takeCell
    · decide +kernel
    · exact part_lifh
  · apply takeCell
    · decide +kernel
    · exact part_lifi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lifn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lifp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lifr
  · decide +kernel

theorem part_lig : scan (.fork initial deck) 15 f_lig 3 691 1186 = true := by decide +kernel
theorem part_lih : scan (.fork initial deck) 15 f_lih 3 791 1187 = true := by decide +kernel
theorem part_lii : scan (.fork initial deck) 15 f_lii 3 891 1188 = true := by decide +kernel
theorem part_lijd : scan (.fork initial deck) 14 f_lijd 4 3991 11893 = true := by decide +kernel
theorem part_liji : scan (.fork initial deck) 14 f_liji 4 8991 11898 = true := by decide +kernel
theorem part_lijj : scan (.fork initial deck) 14 f_lijj 4 9991 11899 = true := by decide +kernel
theorem part_lijk : scan (.fork initial deck) 14 f_lijk 4 10991 11900 = true := by decide +kernel
theorem part_lijq : scan (.fork initial deck) 14 f_lijq 4 16991 11906 = true := by decide +kernel
theorem part_lijs : scan (.fork initial deck) 14 f_lijs 4 18991 11908 = true := by decide +kernel
theorem part_lij : scan (.fork initial deck) 15 f_lij 3 991 1189 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lijd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_liji
  · apply takeCell
    · decide +kernel
    · exact part_lijj
  · apply takeCell
    · decide +kernel
    · exact part_lijk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lijq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lijs

theorem part_lim : scan (.fork initial deck) 15 f_lim 3 1291 1192 = true := by decide +kernel
theorem part_lina : scan (.fork initial deck) 14 f_lina 4 1391 11930 = true := by decide +kernel
theorem part_line : scan (.fork initial deck) 14 f_line 4 5391 11934 = true := by decide +kernel
theorem part_linfi : scan (.fork initial deck) 13 f_linfi 5 86391 119358 = true := by decide +kernel
theorem part_linfj : scan (.fork initial deck) 13 f_linfj 5 96391 119359 = true := by decide +kernel
theorem part_linfq : scan (.fork initial deck) 13 f_linfq 5 166391 119366 = true := by decide +kernel
theorem part_linfr : scan (.fork initial deck) 13 f_linfr 5 176391 119367 = true := by decide +kernel
theorem part_linf : scan (.fork initial deck) 14 f_linf 4 6391 11935 = true := by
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
    · exact part_linfi
  · apply takeCell
    · decide +kernel
    · exact part_linfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_linfq
  · apply takeCell
    · decide +kernel
    · exact part_linfr
  · decide +kernel

theorem part_ling : scan (.fork initial deck) 14 f_ling 4 7391 11936 = true := by decide +kernel
theorem part_linh : scan (.fork initial deck) 14 f_linh 4 8391 11937 = true := by decide +kernel
theorem part_lini : scan (.fork initial deck) 14 f_lini 4 9391 11938 = true := by decide +kernel
theorem part_linn : scan (.fork initial deck) 14 f_linn 4 14391 11943 = true := by decide +kernel
theorem part_lino : scan (.fork initial deck) 14 f_lino 4 15391 11944 = true := by decide +kernel
theorem part_linp : scan (.fork initial deck) 14 f_linp 4 16391 11945 = true := by decide +kernel
theorem part_lin : scan (.fork initial deck) 15 f_lin 3 1391 1193 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lina
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_line
  · apply takeCell
    · decide +kernel
    · exact part_linf
  · apply takeCell
    · decide +kernel
    · exact part_ling
  · apply takeCell
    · decide +kernel
    · exact part_linh
  · apply takeCell
    · decide +kernel
    · exact part_lini
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_linn
  · apply takeCell
    · decide +kernel
    · exact part_lino
  · apply takeCell
    · decide +kernel
    · exact part_linp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lioc : scan (.fork initial deck) 14 f_lioc 4 3491 11942 = true := by decide +kernel
theorem part_lioe : scan (.fork initial deck) 14 f_lioe 4 5491 11944 = true := by decide +kernel
theorem part_lioj : scan (.fork initial deck) 14 f_lioj 4 10491 11949 = true := by decide +kernel
theorem part_liol : scan (.fork initial deck) 14 f_liol 4 12491 11951 = true := by decide +kernel
theorem part_lio : scan (.fork initial deck) 15 f_lio 3 1491 1194 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lioc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lioe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lioj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_liol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lip : scan (.fork initial deck) 15 f_lip 3 1591 1195 = true := by decide +kernel
theorem part_liq : scan (.fork initial deck) 15 f_liq 3 1691 1196 = true := by decide +kernel
theorem part_lis : scan (.fork initial deck) 15 f_lis 3 1891 1198 = true := by decide +kernel
theorem part_li : scan (.fork initial deck) 16 f_li 2 91 118 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lie
  · apply takeCell
    · decide +kernel
    · exact part_lif
  · apply takeCell
    · decide +kernel
    · exact part_lig
  · apply takeCell
    · decide +kernel
    · exact part_lih
  · apply takeCell
    · decide +kernel
    · exact part_lii
  · apply takeCell
    · decide +kernel
    · exact part_lij
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lim
  · apply takeCell
    · decide +kernel
    · exact part_lin
  · apply takeCell
    · decide +kernel
    · exact part_lio
  · apply takeCell
    · decide +kernel
    · exact part_lip
  · apply takeCell
    · decide +kernel
    · exact part_liq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lis

theorem part_ljaa : scan (.fork initial deck) 14 f_ljaa 4 101 11900 = true := by decide +kernel
theorem part_ljae : scan (.fork initial deck) 14 f_ljae 4 4101 11904 = true := by decide +kernel
theorem part_ljaf : scan (.fork initial deck) 14 f_ljaf 4 5101 11905 = true := by decide +kernel
theorem part_ljag : scan (.fork initial deck) 14 f_ljag 4 6101 11906 = true := by decide +kernel
theorem part_ljaj : scan (.fork initial deck) 14 f_ljaj 4 9101 11909 = true := by decide +kernel
theorem part_ljan : scan (.fork initial deck) 14 f_ljan 4 13101 11913 = true := by decide +kernel
theorem part_ljao : scan (.fork initial deck) 14 f_ljao 4 14101 11914 = true := by decide +kernel
theorem part_ljap : scan (.fork initial deck) 14 f_ljap 4 15101 11915 = true := by decide +kernel
theorem part_lja : scan (.fork initial deck) 15 f_lja 3 101 1190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ljaa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljae
  · apply takeCell
    · decide +kernel
    · exact part_ljaf
  · apply takeCell
    · decide +kernel
    · exact part_ljag
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljaj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljan
  · apply takeCell
    · decide +kernel
    · exact part_ljao
  · apply takeCell
    · decide +kernel
    · exact part_ljap
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ljbb : scan (.fork initial deck) 14 f_ljbb 4 1201 11911 = true := by decide +kernel
theorem part_ljbc : scan (.fork initial deck) 14 f_ljbc 4 2201 11912 = true := by decide +kernel
theorem part_ljbd : scan (.fork initial deck) 14 f_ljbd 4 3201 11913 = true := by decide +kernel
theorem part_ljbf : scan (.fork initial deck) 14 f_ljbf 4 5201 11915 = true := by decide +kernel
theorem part_ljbj : scan (.fork initial deck) 14 f_ljbj 4 9201 11919 = true := by decide +kernel
theorem part_ljbk : scan (.fork initial deck) 14 f_ljbk 4 10201 11920 = true := by decide +kernel
theorem part_ljbm : scan (.fork initial deck) 14 f_ljbm 4 12201 11922 = true := by decide +kernel
theorem part_ljbo : scan (.fork initial deck) 14 f_ljbo 4 14201 11924 = true := by decide +kernel
theorem part_ljbs : scan (.fork initial deck) 14 f_ljbs 4 18201 11928 = true := by decide +kernel
theorem part_ljb : scan (.fork initial deck) 15 f_ljb 3 201 1191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljbb
  · apply takeCell
    · decide +kernel
    · exact part_ljbc
  · apply takeCell
    · decide +kernel
    · exact part_ljbd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljbf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljbj
  · apply takeCell
    · decide +kernel
    · exact part_ljbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljbm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljbs

theorem part_ljc : scan (.fork initial deck) 15 f_ljc 3 301 1192 = true := by decide +kernel
theorem part_ljda : scan (.fork initial deck) 14 f_ljda 4 401 11930 = true := by decide +kernel
theorem part_ljdc : scan (.fork initial deck) 14 f_ljdc 4 2401 11932 = true := by decide +kernel
theorem part_ljde : scan (.fork initial deck) 14 f_ljde 4 4401 11934 = true := by decide +kernel
theorem part_ljdf : scan (.fork initial deck) 14 f_ljdf 4 5401 11935 = true := by decide +kernel
theorem part_ljdg : scan (.fork initial deck) 14 f_ljdg 4 6401 11936 = true := by decide +kernel
theorem part_ljdh : scan (.fork initial deck) 14 f_ljdh 4 7401 11937 = true := by decide +kernel
theorem part_ljdj : scan (.fork initial deck) 14 f_ljdj 4 9401 11939 = true := by decide +kernel
theorem part_ljdk : scan (.fork initial deck) 14 f_ljdk 4 10401 11940 = true := by decide +kernel
theorem part_ljdl : scan (.fork initial deck) 14 f_ljdl 4 11401 11941 = true := by decide +kernel
theorem part_ljdo : scan (.fork initial deck) 14 f_ljdo 4 14401 11944 = true := by decide +kernel
theorem part_ljdp : scan (.fork initial deck) 14 f_ljdp 4 15401 11945 = true := by decide +kernel
theorem part_ljdq : scan (.fork initial deck) 14 f_ljdq 4 16401 11946 = true := by decide +kernel
theorem part_ljd : scan (.fork initial deck) 15 f_ljd 3 401 1193 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ljda
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljdc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljde
  · apply takeCell
    · decide +kernel
    · exact part_ljdf
  · apply takeCell
    · decide +kernel
    · exact part_ljdg
  · apply takeCell
    · decide +kernel
    · exact part_ljdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljdj
  · apply takeCell
    · decide +kernel
    · exact part_ljdk
  · apply takeCell
    · decide +kernel
    · exact part_ljdl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljdo
  · apply takeCell
    · decide +kernel
    · exact part_ljdp
  · apply takeCell
    · decide +kernel
    · exact part_ljdq
  · decide +kernel
  · decide +kernel

theorem part_ljeb : scan (.fork initial deck) 14 f_ljeb 4 1501 11941 = true := by decide +kernel
theorem part_ljec : scan (.fork initial deck) 14 f_ljec 4 2501 11942 = true := by decide +kernel
theorem part_ljee : scan (.fork initial deck) 14 f_ljee 4 4501 11944 = true := by decide +kernel
theorem part_ljeg : scan (.fork initial deck) 14 f_ljeg 4 6501 11946 = true := by decide +kernel
theorem part_ljeh : scan (.fork initial deck) 14 f_ljeh 4 7501 11947 = true := by decide +kernel
theorem part_ljep : scan (.fork initial deck) 14 f_ljep 4 15501 11955 = true := by decide +kernel
theorem part_lje : scan (.fork initial deck) 15 f_lje 3 501 1194 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljeb
  · apply takeCell
    · decide +kernel
    · exact part_ljec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljeg
  · apply takeCell
    · decide +kernel
    · exact part_ljeh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljep
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ljf : scan (.fork initial deck) 15 f_ljf 3 601 1195 = true := by decide +kernel
theorem part_ljg : scan (.fork initial deck) 15 f_ljg 3 701 1196 = true := by decide +kernel
theorem part_ljhf : scan (.fork initial deck) 14 f_ljhf 4 5801 11975 = true := by decide +kernel
theorem part_ljhl : scan (.fork initial deck) 14 f_ljhl 4 11801 11981 = true := by decide +kernel
theorem part_ljhp : scan (.fork initial deck) 14 f_ljhp 4 15801 11985 = true := by decide +kernel
theorem part_ljhs : scan (.fork initial deck) 14 f_ljhs 4 18801 11988 = true := by decide +kernel
theorem part_ljh : scan (.fork initial deck) 15 f_ljh 3 801 1197 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljhf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljhp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljhs

theorem part_lji : scan (.fork initial deck) 15 f_lji 3 901 1198 = true := by decide +kernel
theorem part_ljja : scan (.fork initial deck) 14 f_ljja 4 1001 11990 = true := by decide +kernel
theorem part_ljjb : scan (.fork initial deck) 14 f_ljjb 4 2001 11991 = true := by decide +kernel
theorem part_ljjc : scan (.fork initial deck) 14 f_ljjc 4 3001 11992 = true := by decide +kernel
theorem part_ljjd : scan (.fork initial deck) 14 f_ljjd 4 4001 11993 = true := by decide +kernel
theorem part_ljje : scan (.fork initial deck) 14 f_ljje 4 5001 11994 = true := by decide +kernel
theorem part_ljjj : scan (.fork initial deck) 14 f_ljjj 4 10001 11999 = true := by decide +kernel
theorem part_ljjk : scan (.fork initial deck) 14 f_ljjk 4 11001 12000 = true := by decide +kernel
theorem part_ljjl : scan (.fork initial deck) 14 f_ljjl 4 12001 12001 = true := by decide +kernel
theorem part_ljjn : scan (.fork initial deck) 14 f_ljjn 4 14001 12003 = true := by decide +kernel
theorem part_ljjo : scan (.fork initial deck) 14 f_ljjo 4 15001 12004 = true := by decide +kernel
theorem part_ljjp : scan (.fork initial deck) 14 f_ljjp 4 16001 12005 = true := by decide +kernel
theorem part_ljjq : scan (.fork initial deck) 14 f_ljjq 4 17001 12006 = true := by decide +kernel
theorem part_ljjr : scan (.fork initial deck) 14 f_ljjr 4 18001 12007 = true := by decide +kernel
theorem part_ljj : scan (.fork initial deck) 15 f_ljj 3 1001 1199 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ljja
  · apply takeCell
    · decide +kernel
    · exact part_ljjb
  · apply takeCell
    · decide +kernel
    · exact part_ljjc
  · apply takeCell
    · decide +kernel
    · exact part_ljjd
  · apply takeCell
    · decide +kernel
    · exact part_ljje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljjj
  · apply takeCell
    · decide +kernel
    · exact part_ljjk
  · apply takeCell
    · decide +kernel
    · exact part_ljjl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljjn
  · apply takeCell
    · decide +kernel
    · exact part_ljjo
  · apply takeCell
    · decide +kernel
    · exact part_ljjp
  · apply takeCell
    · decide +kernel
    · exact part_ljjq
  · apply takeCell
    · decide +kernel
    · exact part_ljjr
  · decide +kernel

theorem part_ljka : scan (.fork initial deck) 14 f_ljka 4 1101 12000 = true := by decide +kernel
theorem part_ljkb : scan (.fork initial deck) 14 f_ljkb 4 2101 12001 = true := by decide +kernel
theorem part_ljkc : scan (.fork initial deck) 14 f_ljkc 4 3101 12002 = true := by decide +kernel
theorem part_ljke : scan (.fork initial deck) 14 f_ljke 4 5101 12004 = true := by decide +kernel
theorem part_ljkf : scan (.fork initial deck) 14 f_ljkf 4 6101 12005 = true := by decide +kernel
theorem part_ljkg : scan (.fork initial deck) 14 f_ljkg 4 7101 12006 = true := by decide +kernel
theorem part_ljkj : scan (.fork initial deck) 14 f_ljkj 4 10101 12009 = true := by decide +kernel
theorem part_ljkk : scan (.fork initial deck) 14 f_ljkk 4 11101 12010 = true := by decide +kernel
theorem part_ljkn : scan (.fork initial deck) 14 f_ljkn 4 14101 12013 = true := by decide +kernel
theorem part_ljk : scan (.fork initial deck) 15 f_ljk 3 1101 1200 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ljka
  · apply takeCell
    · decide +kernel
    · exact part_ljkb
  · apply takeCell
    · decide +kernel
    · exact part_ljkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljke
  · apply takeCell
    · decide +kernel
    · exact part_ljkf
  · apply takeCell
    · decide +kernel
    · exact part_ljkg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljkj
  · apply takeCell
    · decide +kernel
    · exact part_ljkk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljkn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ljl : scan (.fork initial deck) 15 f_ljl 3 1201 1201 = true := by decide +kernel
theorem part_ljmc : scan (.fork initial deck) 14 f_ljmc 4 3301 12022 = true := by decide +kernel
theorem part_ljmd : scan (.fork initial deck) 14 f_ljmd 4 4301 12023 = true := by decide +kernel
theorem part_ljme : scan (.fork initial deck) 14 f_ljme 4 5301 12024 = true := by decide +kernel
theorem part_ljmf : scan (.fork initial deck) 14 f_ljmf 4 6301 12025 = true := by decide +kernel
theorem part_ljmg : scan (.fork initial deck) 14 f_ljmg 4 7301 12026 = true := by decide +kernel
theorem part_ljmh : scan (.fork initial deck) 14 f_ljmh 4 8301 12027 = true := by decide +kernel
theorem part_ljmi : scan (.fork initial deck) 14 f_ljmi 4 9301 12028 = true := by decide +kernel
theorem part_ljmj : scan (.fork initial deck) 14 f_ljmj 4 10301 12029 = true := by decide +kernel
theorem part_ljmk : scan (.fork initial deck) 14 f_ljmk 4 11301 12030 = true := by decide +kernel
theorem part_ljmm : scan (.fork initial deck) 14 f_ljmm 4 13301 12032 = true := by decide +kernel
theorem part_ljmp : scan (.fork initial deck) 14 f_ljmp 4 16301 12035 = true := by decide +kernel
theorem part_ljm : scan (.fork initial deck) 15 f_ljm 3 1301 1202 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljmc
  · apply takeCell
    · decide +kernel
    · exact part_ljmd
  · apply takeCell
    · decide +kernel
    · exact part_ljme
  · apply takeCell
    · decide +kernel
    · exact part_ljmf
  · apply takeCell
    · decide +kernel
    · exact part_ljmg
  · apply takeCell
    · decide +kernel
    · exact part_ljmh
  · apply takeCell
    · decide +kernel
    · exact part_ljmi
  · apply takeCell
    · decide +kernel
    · exact part_ljmj
  · apply takeCell
    · decide +kernel
    · exact part_ljmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljmm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljmp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ljnb : scan (.fork initial deck) 14 f_ljnb 4 2401 12031 = true := by decide +kernel
theorem part_ljnc : scan (.fork initial deck) 14 f_ljnc 4 3401 12032 = true := by decide +kernel
theorem part_ljnd : scan (.fork initial deck) 14 f_ljnd 4 4401 12033 = true := by decide +kernel
theorem part_ljne : scan (.fork initial deck) 14 f_ljne 4 5401 12034 = true := by decide +kernel
theorem part_ljnj : scan (.fork initial deck) 14 f_ljnj 4 10401 12039 = true := by decide +kernel
theorem part_ljn : scan (.fork initial deck) 15 f_ljn 3 1401 1203 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljnb
  · apply takeCell
    · decide +kernel
    · exact part_ljnc
  · apply takeCell
    · decide +kernel
    · exact part_ljnd
  · apply takeCell
    · decide +kernel
    · exact part_ljne
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ljo : scan (.fork initial deck) 15 f_ljo 3 1501 1204 = true := by decide +kernel
theorem part_ljpi : scan (.fork initial deck) 14 f_ljpi 4 9601 12058 = true := by decide +kernel
theorem part_ljpj : scan (.fork initial deck) 14 f_ljpj 4 10601 12059 = true := by decide +kernel
theorem part_ljpr : scan (.fork initial deck) 14 f_ljpr 4 18601 12067 = true := by decide +kernel
theorem part_ljps : scan (.fork initial deck) 14 f_ljps 4 19601 12068 = true := by decide +kernel
theorem part_ljp : scan (.fork initial deck) 15 f_ljp 3 1601 1205 = true := by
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
    · exact part_ljpi
  · apply takeCell
    · decide +kernel
    · exact part_ljpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljpr
  · apply takeCell
    · decide +kernel
    · exact part_ljps

theorem part_ljq : scan (.fork initial deck) 15 f_ljq 3 1701 1206 = true := by decide +kernel
theorem part_ljra : scan (.fork initial deck) 14 f_ljra 4 1801 12070 = true := by decide +kernel
theorem part_ljrb : scan (.fork initial deck) 14 f_ljrb 4 2801 12071 = true := by decide +kernel
theorem part_ljrc : scan (.fork initial deck) 14 f_ljrc 4 3801 12072 = true := by decide +kernel
theorem part_ljrd : scan (.fork initial deck) 14 f_ljrd 4 4801 12073 = true := by decide +kernel
theorem part_ljrj : scan (.fork initial deck) 14 f_ljrj 4 10801 12079 = true := by decide +kernel
theorem part_ljrs : scan (.fork initial deck) 14 f_ljrs 4 19801 12088 = true := by decide +kernel
theorem part_ljr : scan (.fork initial deck) 15 f_ljr 3 1801 1207 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ljra
  · apply takeCell
    · decide +kernel
    · exact part_ljrb
  · apply takeCell
    · decide +kernel
    · exact part_ljrc
  · apply takeCell
    · decide +kernel
    · exact part_ljrd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ljrj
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
    · exact part_ljrs

theorem part_ljs : scan (.fork initial deck) 15 f_ljs 3 1901 1208 = true := by decide +kernel
theorem part_lj : scan (.fork initial deck) 16 f_lj 2 101 119 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lja
  · apply takeCell
    · decide +kernel
    · exact part_ljb
  · apply takeCell
    · decide +kernel
    · exact part_ljc
  · apply takeCell
    · decide +kernel
    · exact part_ljd
  · apply takeCell
    · decide +kernel
    · exact part_lje
  · apply takeCell
    · decide +kernel
    · exact part_ljf
  · apply takeCell
    · decide +kernel
    · exact part_ljg
  · apply takeCell
    · decide +kernel
    · exact part_ljh
  · apply takeCell
    · decide +kernel
    · exact part_lji
  · apply takeCell
    · decide +kernel
    · exact part_ljj
  · apply takeCell
    · decide +kernel
    · exact part_ljk
  · apply takeCell
    · decide +kernel
    · exact part_ljl
  · apply takeCell
    · decide +kernel
    · exact part_ljm
  · apply takeCell
    · decide +kernel
    · exact part_ljn
  · apply takeCell
    · decide +kernel
    · exact part_ljo
  · apply takeCell
    · decide +kernel
    · exact part_ljp
  · apply takeCell
    · decide +kernel
    · exact part_ljq
  · apply takeCell
    · decide +kernel
    · exact part_ljr
  · apply takeCell
    · decide +kernel
    · exact part_ljs

theorem part_lkb : scan (.fork initial deck) 15 f_lkb 3 211 1201 = true := by decide +kernel
theorem part_lkc : scan (.fork initial deck) 15 f_lkc 3 311 1202 = true := by decide +kernel
theorem part_lkg : scan (.fork initial deck) 15 f_lkg 3 711 1206 = true := by decide +kernel
theorem part_lkh : scan (.fork initial deck) 15 f_lkh 3 811 1207 = true := by decide +kernel
theorem part_lki : scan (.fork initial deck) 15 f_lki 3 911 1208 = true := by decide +kernel
theorem part_lkj : scan (.fork initial deck) 15 f_lkj 3 1011 1209 = true := by decide +kernel
theorem part_lkk : scan (.fork initial deck) 15 f_lkk 3 1111 1210 = true := by decide +kernel
theorem part_lkr : scan (.fork initial deck) 15 f_lkr 3 1811 1217 = true := by decide +kernel
theorem part_lk : scan (.fork initial deck) 16 f_lk 2 111 120 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lkb
  · apply takeCell
    · decide +kernel
    · exact part_lkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lkg
  · apply takeCell
    · decide +kernel
    · exact part_lkh
  · apply takeCell
    · decide +kernel
    · exact part_lki
  · apply takeCell
    · decide +kernel
    · exact part_lkj
  · apply takeCell
    · decide +kernel
    · exact part_lkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lkr
  · decide +kernel

theorem part_ll : scan (.fork initial deck) 16 f_ll 2 121 121 = true := by decide +kernel
theorem part_lm : scan (.fork initial deck) 16 f_lm 2 131 122 = true := by decide +kernel
theorem part_ln : scan (.fork initial deck) 16 f_ln 2 141 123 = true := by decide +kernel
theorem part_lo : scan (.fork initial deck) 16 f_lo 2 151 124 = true := by decide +kernel
theorem part_lpa : scan (.fork initial deck) 15 f_lpa 3 161 1250 = true := by decide +kernel
theorem part_lph : scan (.fork initial deck) 15 f_lph 3 861 1257 = true := by decide +kernel
theorem part_lpi : scan (.fork initial deck) 15 f_lpi 3 961 1258 = true := by decide +kernel
theorem part_lpj : scan (.fork initial deck) 15 f_lpj 3 1061 1259 = true := by decide +kernel
theorem part_lpk : scan (.fork initial deck) 15 f_lpk 3 1161 1260 = true := by decide +kernel
theorem part_lppj : scan (.fork initial deck) 14 f_lppj 4 10661 12659 = true := by decide +kernel
theorem part_lppl : scan (.fork initial deck) 14 f_lppl 4 12661 12661 = true := by decide +kernel
theorem part_lppm : scan (.fork initial deck) 14 f_lppm 4 13661 12662 = true := by decide +kernel
theorem part_lppn : scan (.fork initial deck) 14 f_lppn 4 14661 12663 = true := by decide +kernel
theorem part_lppo : scan (.fork initial deck) 14 f_lppo 4 15661 12664 = true := by decide +kernel
theorem part_lpp : scan (.fork initial deck) 15 f_lpp 3 1661 1265 = true := by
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
    · exact part_lppj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lppl
  · apply takeCell
    · decide +kernel
    · exact part_lppm
  · apply takeCell
    · decide +kernel
    · exact part_lppn
  · apply takeCell
    · decide +kernel
    · exact part_lppo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lpqa : scan (.fork initial deck) 14 f_lpqa 4 1761 12660 = true := by decide +kernel
theorem part_lpqb : scan (.fork initial deck) 14 f_lpqb 4 2761 12661 = true := by decide +kernel
theorem part_lpqc : scan (.fork initial deck) 14 f_lpqc 4 3761 12662 = true := by decide +kernel
theorem part_lpqd : scan (.fork initial deck) 14 f_lpqd 4 4761 12663 = true := by decide +kernel
theorem part_lpqi : scan (.fork initial deck) 14 f_lpqi 4 9761 12668 = true := by decide +kernel
theorem part_lpqj : scan (.fork initial deck) 14 f_lpqj 4 10761 12669 = true := by decide +kernel
theorem part_lpqk : scan (.fork initial deck) 14 f_lpqk 4 11761 12670 = true := by decide +kernel
theorem part_lpql : scan (.fork initial deck) 14 f_lpql 4 12761 12671 = true := by decide +kernel
theorem part_lpqq : scan (.fork initial deck) 14 f_lpqq 4 17761 12676 = true := by decide +kernel
theorem part_lpqr : scan (.fork initial deck) 14 f_lpqr 4 18761 12677 = true := by decide +kernel
theorem part_lpqs : scan (.fork initial deck) 14 f_lpqs 4 19761 12678 = true := by decide +kernel
theorem part_lpq : scan (.fork initial deck) 15 f_lpq 3 1761 1266 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lpqa
  · apply takeCell
    · decide +kernel
    · exact part_lpqb
  · apply takeCell
    · decide +kernel
    · exact part_lpqc
  · apply takeCell
    · decide +kernel
    · exact part_lpqd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lpqi
  · apply takeCell
    · decide +kernel
    · exact part_lpqj
  · apply takeCell
    · decide +kernel
    · exact part_lpqk
  · apply takeCell
    · decide +kernel
    · exact part_lpql
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lpqq
  · apply takeCell
    · decide +kernel
    · exact part_lpqr
  · apply takeCell
    · decide +kernel
    · exact part_lpqs

theorem part_lprf : scan (.fork initial deck) 14 f_lprf 4 6861 12675 = true := by decide +kernel
theorem part_lprn : scan (.fork initial deck) 14 f_lprn 4 14861 12683 = true := by decide +kernel
theorem part_lpro : scan (.fork initial deck) 14 f_lpro 4 15861 12684 = true := by decide +kernel
theorem part_lprp : scan (.fork initial deck) 14 f_lprp 4 16861 12685 = true := by decide +kernel
theorem part_lprq : scan (.fork initial deck) 14 f_lprq 4 17861 12686 = true := by decide +kernel
theorem part_lprr : scan (.fork initial deck) 14 f_lprr 4 18861 12687 = true := by decide +kernel
theorem part_lpr : scan (.fork initial deck) 15 f_lpr 3 1861 1267 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lprf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lprn
  · apply takeCell
    · decide +kernel
    · exact part_lpro
  · apply takeCell
    · decide +kernel
    · exact part_lprp
  · apply takeCell
    · decide +kernel
    · exact part_lprq
  · apply takeCell
    · decide +kernel
    · exact part_lprr
  · decide +kernel

theorem part_lpsc : scan (.fork initial deck) 14 f_lpsc 4 3961 12682 = true := by decide +kernel
theorem part_lpsd : scan (.fork initial deck) 14 f_lpsd 4 4961 12683 = true := by decide +kernel
theorem part_lpse : scan (.fork initial deck) 14 f_lpse 4 5961 12684 = true := by decide +kernel
theorem part_lpsf : scan (.fork initial deck) 14 f_lpsf 4 6961 12685 = true := by decide +kernel
theorem part_lpsk : scan (.fork initial deck) 14 f_lpsk 4 11961 12690 = true := by decide +kernel
theorem part_lpsl : scan (.fork initial deck) 14 f_lpsl 4 12961 12691 = true := by decide +kernel
theorem part_lpsm : scan (.fork initial deck) 14 f_lpsm 4 13961 12692 = true := by decide +kernel
theorem part_lpsn : scan (.fork initial deck) 14 f_lpsn 4 14961 12693 = true := by decide +kernel
theorem part_lpso : scan (.fork initial deck) 14 f_lpso 4 15961 12694 = true := by decide +kernel
theorem part_lps : scan (.fork initial deck) 15 f_lps 3 1961 1268 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lpsc
  · apply takeCell
    · decide +kernel
    · exact part_lpsd
  · apply takeCell
    · decide +kernel
    · exact part_lpse
  · apply takeCell
    · decide +kernel
    · exact part_lpsf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lpsk
  · apply takeCell
    · decide +kernel
    · exact part_lpsl
  · apply takeCell
    · decide +kernel
    · exact part_lpsm
  · apply takeCell
    · decide +kernel
    · exact part_lpsn
  · apply takeCell
    · decide +kernel
    · exact part_lpso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_lp : scan (.fork initial deck) 16 f_lp 2 161 125 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_lpa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lph
  · apply takeCell
    · decide +kernel
    · exact part_lpi
  · apply takeCell
    · decide +kernel
    · exact part_lpj
  · apply takeCell
    · decide +kernel
    · exact part_lpk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_lpp
  · apply takeCell
    · decide +kernel
    · exact part_lpq
  · apply takeCell
    · decide +kernel
    · exact part_lpr
  · apply takeCell
    · decide +kernel
    · exact part_lps

theorem part_l : scan (.fork initial deck) 17 f_l 1 11 11 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_la
  · apply takeCell
    · decide +kernel
    · exact part_lb
  · apply takeCell
    · decide +kernel
    · exact part_lc
  · apply takeCell
    · decide +kernel
    · exact part_ld
  · apply takeCell
    · decide +kernel
    · exact part_le
  · apply takeCell
    · decide +kernel
    · exact part_lf
  · apply takeCell
    · decide +kernel
    · exact part_lg
  · apply takeCell
    · decide +kernel
    · exact part_lh
  · apply takeCell
    · decide +kernel
    · exact part_li
  · apply takeCell
    · decide +kernel
    · exact part_lj
  · apply takeCell
    · decide +kernel
    · exact part_lk
  · apply takeCell
    · decide +kernel
    · exact part_ll
  · apply takeCell
    · decide +kernel
    · exact part_lm
  · apply takeCell
    · decide +kernel
    · exact part_ln
  · apply takeCell
    · decide +kernel
    · exact part_lo
  · apply takeCell
    · decide +kernel
    · exact part_lp
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Exacts
