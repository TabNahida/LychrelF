import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_baaa : scan (.fork initial deck) 14 f_baaa 4 1 1000 = true := by decide +kernel
theorem part_baab : scan (.fork initial deck) 14 f_baab 4 1001 1001 = true := by decide +kernel
theorem part_baag : scan (.fork initial deck) 14 f_baag 4 6001 1006 = true := by decide +kernel
theorem part_baah : scan (.fork initial deck) 14 f_baah 4 7001 1007 = true := by decide +kernel
theorem part_baai : scan (.fork initial deck) 14 f_baai 4 8001 1008 = true := by decide +kernel
theorem part_baa : scan (.fork initial deck) 15 f_baa 3 1 100 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_baaa
  · apply takeCell
    · decide +kernel
    · exact part_baab
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_baag
  · apply takeCell
    · decide +kernel
    · exact part_baah
  · apply takeCell
    · decide +kernel
    · exact part_baai
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bab : scan (.fork initial deck) 15 f_bab 3 101 101 = true := by decide +kernel
theorem part_bac : scan (.fork initial deck) 15 f_bac 3 201 102 = true := by decide +kernel
theorem part_bad : scan (.fork initial deck) 15 f_bad 3 301 103 = true := by decide +kernel
theorem part_bae : scan (.fork initial deck) 15 f_bae 3 401 104 = true := by decide +kernel
theorem part_baf : scan (.fork initial deck) 15 f_baf 3 501 105 = true := by decide +kernel
theorem part_bag : scan (.fork initial deck) 15 f_bag 3 601 106 = true := by decide +kernel
theorem part_bai : scan (.fork initial deck) 15 f_bai 3 801 108 = true := by decide +kernel
theorem part_bajj : scan (.fork initial deck) 14 f_bajj 4 9901 1099 = true := by decide +kernel
theorem part_bajk : scan (.fork initial deck) 14 f_bajk 4 10901 1100 = true := by decide +kernel
theorem part_bajm : scan (.fork initial deck) 14 f_bajm 4 12901 1102 = true := by decide +kernel
theorem part_bajn : scan (.fork initial deck) 14 f_bajn 4 13901 1103 = true := by decide +kernel
theorem part_bajo : scan (.fork initial deck) 14 f_bajo 4 14901 1104 = true := by decide +kernel
theorem part_bajp : scan (.fork initial deck) 14 f_bajp 4 15901 1105 = true := by decide +kernel
theorem part_bajq : scan (.fork initial deck) 14 f_bajq 4 16901 1106 = true := by decide +kernel
theorem part_bajr : scan (.fork initial deck) 14 f_bajr 4 17901 1107 = true := by decide +kernel
theorem part_bajs : scan (.fork initial deck) 14 f_bajs 4 18901 1108 = true := by decide +kernel
theorem part_baj : scan (.fork initial deck) 15 f_baj 3 901 109 = true := by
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
    · exact part_bajj
  · apply takeCell
    · decide +kernel
    · exact part_bajk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bajm
  · apply takeCell
    · decide +kernel
    · exact part_bajn
  · apply takeCell
    · decide +kernel
    · exact part_bajo
  · apply takeCell
    · decide +kernel
    · exact part_bajp
  · apply takeCell
    · decide +kernel
    · exact part_bajq
  · apply takeCell
    · decide +kernel
    · exact part_bajr
  · apply takeCell
    · decide +kernel
    · exact part_bajs

theorem part_bakb : scan (.fork initial deck) 14 f_bakb 4 2001 1101 = true := by decide +kernel
theorem part_bakc : scan (.fork initial deck) 14 f_bakc 4 3001 1102 = true := by decide +kernel
theorem part_bake : scan (.fork initial deck) 14 f_bake 4 5001 1104 = true := by decide +kernel
theorem part_bakh : scan (.fork initial deck) 14 f_bakh 4 8001 1107 = true := by decide +kernel
theorem part_bakj : scan (.fork initial deck) 14 f_bakj 4 10001 1109 = true := by decide +kernel
theorem part_bakk : scan (.fork initial deck) 14 f_bakk 4 11001 1110 = true := by decide +kernel
theorem part_bak : scan (.fork initial deck) 15 f_bak 3 1001 110 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bakb
  · apply takeCell
    · decide +kernel
    · exact part_bakc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bake
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bakh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bakj
  · apply takeCell
    · decide +kernel
    · exact part_bakk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bal : scan (.fork initial deck) 15 f_bal 3 1101 111 = true := by decide +kernel
theorem part_bam : scan (.fork initial deck) 15 f_bam 3 1201 112 = true := by decide +kernel
theorem part_ban : scan (.fork initial deck) 15 f_ban 3 1301 113 = true := by decide +kernel
theorem part_baof : scan (.fork initial deck) 14 f_baof 4 6401 1145 = true := by decide +kernel
theorem part_baog : scan (.fork initial deck) 14 f_baog 4 7401 1146 = true := by decide +kernel
theorem part_baoj : scan (.fork initial deck) 14 f_baoj 4 10401 1149 = true := by decide +kernel
theorem part_baok : scan (.fork initial deck) 14 f_baok 4 11401 1150 = true := by decide +kernel
theorem part_baol : scan (.fork initial deck) 14 f_baol 4 12401 1151 = true := by decide +kernel
theorem part_baom : scan (.fork initial deck) 14 f_baom 4 13401 1152 = true := by decide +kernel
theorem part_bao : scan (.fork initial deck) 15 f_bao 3 1401 114 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_baof
  · apply takeCell
    · decide +kernel
    · exact part_baog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_baoj
  · apply takeCell
    · decide +kernel
    · exact part_baok
  · apply takeCell
    · decide +kernel
    · exact part_baol
  · apply takeCell
    · decide +kernel
    · exact part_baom
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bap : scan (.fork initial deck) 15 f_bap 3 1501 115 = true := by decide +kernel
theorem part_baq : scan (.fork initial deck) 15 f_baq 3 1601 116 = true := by decide +kernel
theorem part_bar : scan (.fork initial deck) 15 f_bar 3 1701 117 = true := by decide +kernel
theorem part_bas : scan (.fork initial deck) 15 f_bas 3 1801 118 = true := by decide +kernel
theorem part_ba : scan (.fork initial deck) 16 f_ba 2 1 10 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_baa
  · apply takeCell
    · decide +kernel
    · exact part_bab
  · apply takeCell
    · decide +kernel
    · exact part_bac
  · apply takeCell
    · decide +kernel
    · exact part_bad
  · apply takeCell
    · decide +kernel
    · exact part_bae
  · apply takeCell
    · decide +kernel
    · exact part_baf
  · apply takeCell
    · decide +kernel
    · exact part_bag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bai
  · apply takeCell
    · decide +kernel
    · exact part_baj
  · apply takeCell
    · decide +kernel
    · exact part_bak
  · apply takeCell
    · decide +kernel
    · exact part_bal
  · apply takeCell
    · decide +kernel
    · exact part_bam
  · apply takeCell
    · decide +kernel
    · exact part_ban
  · apply takeCell
    · decide +kernel
    · exact part_bao
  · apply takeCell
    · decide +kernel
    · exact part_bap
  · apply takeCell
    · decide +kernel
    · exact part_baq
  · apply takeCell
    · decide +kernel
    · exact part_bar
  · apply takeCell
    · decide +kernel
    · exact part_bas

theorem part_bbaa : scan (.fork initial deck) 14 f_bbaa 4 11 1100 = true := by decide +kernel
theorem part_bbab : scan (.fork initial deck) 14 f_bbab 4 1011 1101 = true := by decide +kernel
theorem part_bbac : scan (.fork initial deck) 14 f_bbac 4 2011 1102 = true := by decide +kernel
theorem part_bbad : scan (.fork initial deck) 14 f_bbad 4 3011 1103 = true := by decide +kernel
theorem part_bbae : scan (.fork initial deck) 14 f_bbae 4 4011 1104 = true := by decide +kernel
theorem part_bbaf : scan (.fork initial deck) 14 f_bbaf 4 5011 1105 = true := by decide +kernel
theorem part_bbah : scan (.fork initial deck) 14 f_bbah 4 7011 1107 = true := by decide +kernel
theorem part_bbaj : scan (.fork initial deck) 14 f_bbaj 4 9011 1109 = true := by decide +kernel
theorem part_bbak : scan (.fork initial deck) 14 f_bbak 4 10011 1110 = true := by decide +kernel
theorem part_bba : scan (.fork initial deck) 15 f_bba 3 11 110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bbaa
  · apply takeCell
    · decide +kernel
    · exact part_bbab
  · apply takeCell
    · decide +kernel
    · exact part_bbac
  · apply takeCell
    · decide +kernel
    · exact part_bbad
  · apply takeCell
    · decide +kernel
    · exact part_bbae
  · apply takeCell
    · decide +kernel
    · exact part_bbaf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbaj
  · apply takeCell
    · decide +kernel
    · exact part_bbak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbbb : scan (.fork initial deck) 14 f_bbbb 4 1111 1111 = true := by decide +kernel
theorem part_bbbc : scan (.fork initial deck) 14 f_bbbc 4 2111 1112 = true := by decide +kernel
theorem part_bbbd : scan (.fork initial deck) 14 f_bbbd 4 3111 1113 = true := by decide +kernel
theorem part_bbbe : scan (.fork initial deck) 14 f_bbbe 4 4111 1114 = true := by decide +kernel
theorem part_bbbf : scan (.fork initial deck) 14 f_bbbf 4 5111 1115 = true := by decide +kernel
theorem part_bbbh : scan (.fork initial deck) 14 f_bbbh 4 7111 1117 = true := by decide +kernel
theorem part_bbbi : scan (.fork initial deck) 14 f_bbbi 4 8111 1118 = true := by decide +kernel
theorem part_bbbj : scan (.fork initial deck) 14 f_bbbj 4 9111 1119 = true := by decide +kernel
theorem part_bbbk : scan (.fork initial deck) 14 f_bbbk 4 10111 1120 = true := by decide +kernel
theorem part_bbbl : scan (.fork initial deck) 14 f_bbbl 4 11111 1121 = true := by decide +kernel
theorem part_bbb : scan (.fork initial deck) 15 f_bbb 3 111 111 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbbb
  · apply takeCell
    · decide +kernel
    · exact part_bbbc
  · apply takeCell
    · decide +kernel
    · exact part_bbbd
  · apply takeCell
    · decide +kernel
    · exact part_bbbe
  · apply takeCell
    · decide +kernel
    · exact part_bbbf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbbh
  · apply takeCell
    · decide +kernel
    · exact part_bbbi
  · apply takeCell
    · decide +kernel
    · exact part_bbbj
  · apply takeCell
    · decide +kernel
    · exact part_bbbk
  · apply takeCell
    · decide +kernel
    · exact part_bbbl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbca : scan (.fork initial deck) 14 f_bbca 4 211 1120 = true := by decide +kernel
theorem part_bbcb : scan (.fork initial deck) 14 f_bbcb 4 1211 1121 = true := by decide +kernel
theorem part_bbcc : scan (.fork initial deck) 14 f_bbcc 4 2211 1122 = true := by decide +kernel
theorem part_bbcd : scan (.fork initial deck) 14 f_bbcd 4 3211 1123 = true := by decide +kernel
theorem part_bbcec : scan (.fork initial deck) 13 f_bbcec 5 24211 11242 = true := by decide +kernel
theorem part_bbced : scan (.fork initial deck) 13 f_bbced 5 34211 11243 = true := by decide +kernel
theorem part_bbcee : scan (.fork initial deck) 13 f_bbcee 5 44211 11244 = true := by decide +kernel
theorem part_bbcef : scan (.fork initial deck) 13 f_bbcef 5 54211 11245 = true := by decide +kernel
theorem part_bbcem : scan (.fork initial deck) 13 f_bbcem 5 124211 11252 = true := by decide +kernel
theorem part_bbce : scan (.fork initial deck) 14 f_bbce 4 4211 1124 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbcec
  · apply takeCell
    · decide +kernel
    · exact part_bbced
  · apply takeCell
    · decide +kernel
    · exact part_bbcee
  · apply takeCell
    · decide +kernel
    · exact part_bbcef
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbcem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbcf : scan (.fork initial deck) 14 f_bbcf 4 5211 1125 = true := by decide +kernel
theorem part_bbcg : scan (.fork initial deck) 14 f_bbcg 4 6211 1126 = true := by decide +kernel
theorem part_bbch : scan (.fork initial deck) 14 f_bbch 4 7211 1127 = true := by decide +kernel
theorem part_bbci : scan (.fork initial deck) 14 f_bbci 4 8211 1128 = true := by decide +kernel
theorem part_bbcj : scan (.fork initial deck) 14 f_bbcj 4 9211 1129 = true := by decide +kernel
theorem part_bbckj : scan (.fork initial deck) 13 f_bbckj 5 100211 11309 = true := by decide +kernel
theorem part_bbckl : scan (.fork initial deck) 13 f_bbckl 5 120211 11311 = true := by decide +kernel
theorem part_bbckp : scan (.fork initial deck) 13 f_bbckp 5 160211 11315 = true := by decide +kernel
theorem part_bbck : scan (.fork initial deck) 14 f_bbck 4 10211 1130 = true := by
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
    · exact part_bbckj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbckl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbckp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbcm : scan (.fork initial deck) 14 f_bbcm 4 12211 1132 = true := by decide +kernel
theorem part_bbc : scan (.fork initial deck) 15 f_bbc 3 211 112 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bbca
  · apply takeCell
    · decide +kernel
    · exact part_bbcb
  · apply takeCell
    · decide +kernel
    · exact part_bbcc
  · apply takeCell
    · decide +kernel
    · exact part_bbcd
  · apply takeCell
    · decide +kernel
    · exact part_bbce
  · apply takeCell
    · decide +kernel
    · exact part_bbcf
  · apply takeCell
    · decide +kernel
    · exact part_bbcg
  · apply takeCell
    · decide +kernel
    · exact part_bbch
  · apply takeCell
    · decide +kernel
    · exact part_bbci
  · apply takeCell
    · decide +kernel
    · exact part_bbcj
  · apply takeCell
    · decide +kernel
    · exact part_bbck
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbcm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbdb : scan (.fork initial deck) 14 f_bbdb 4 1311 1131 = true := by decide +kernel
theorem part_bbdd : scan (.fork initial deck) 14 f_bbdd 4 3311 1133 = true := by decide +kernel
theorem part_bbde : scan (.fork initial deck) 14 f_bbde 4 4311 1134 = true := by decide +kernel
theorem part_bbdf : scan (.fork initial deck) 14 f_bbdf 4 5311 1135 = true := by decide +kernel
theorem part_bbdg : scan (.fork initial deck) 14 f_bbdg 4 6311 1136 = true := by decide +kernel
theorem part_bbdh : scan (.fork initial deck) 14 f_bbdh 4 7311 1137 = true := by decide +kernel
theorem part_bbdi : scan (.fork initial deck) 14 f_bbdi 4 8311 1138 = true := by decide +kernel
theorem part_bbdj : scan (.fork initial deck) 14 f_bbdj 4 9311 1139 = true := by decide +kernel
theorem part_bbdk : scan (.fork initial deck) 14 f_bbdk 4 10311 1140 = true := by decide +kernel
theorem part_bbdl : scan (.fork initial deck) 14 f_bbdl 4 11311 1141 = true := by decide +kernel
theorem part_bbdn : scan (.fork initial deck) 14 f_bbdn 4 13311 1143 = true := by decide +kernel
theorem part_bbd : scan (.fork initial deck) 15 f_bbd 3 311 113 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbdb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbdd
  · apply takeCell
    · decide +kernel
    · exact part_bbde
  · apply takeCell
    · decide +kernel
    · exact part_bbdf
  · apply takeCell
    · decide +kernel
    · exact part_bbdg
  · apply takeCell
    · decide +kernel
    · exact part_bbdh
  · apply takeCell
    · decide +kernel
    · exact part_bbdi
  · apply takeCell
    · decide +kernel
    · exact part_bbdj
  · apply takeCell
    · decide +kernel
    · exact part_bbdk
  · apply takeCell
    · decide +kernel
    · exact part_bbdl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbdn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbee : scan (.fork initial deck) 14 f_bbee 4 4411 1144 = true := by decide +kernel
theorem part_bbef : scan (.fork initial deck) 14 f_bbef 4 5411 1145 = true := by decide +kernel
theorem part_bbeh : scan (.fork initial deck) 14 f_bbeh 4 7411 1147 = true := by decide +kernel
theorem part_bbei : scan (.fork initial deck) 14 f_bbei 4 8411 1148 = true := by decide +kernel
theorem part_bbej : scan (.fork initial deck) 14 f_bbej 4 9411 1149 = true := by decide +kernel
theorem part_bben : scan (.fork initial deck) 14 f_bben 4 13411 1153 = true := by decide +kernel
theorem part_bbeo : scan (.fork initial deck) 14 f_bbeo 4 14411 1154 = true := by decide +kernel
theorem part_bbe : scan (.fork initial deck) 15 f_bbe 3 411 114 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbee
  · apply takeCell
    · decide +kernel
    · exact part_bbef
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbeh
  · apply takeCell
    · decide +kernel
    · exact part_bbei
  · apply takeCell
    · decide +kernel
    · exact part_bbej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bben
  · apply takeCell
    · decide +kernel
    · exact part_bbeo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbfg : scan (.fork initial deck) 14 f_bbfg 4 6511 1156 = true := by decide +kernel
theorem part_bbfh : scan (.fork initial deck) 14 f_bbfh 4 7511 1157 = true := by decide +kernel
theorem part_bbfi : scan (.fork initial deck) 14 f_bbfi 4 8511 1158 = true := by decide +kernel
theorem part_bbfj : scan (.fork initial deck) 14 f_bbfj 4 9511 1159 = true := by decide +kernel
theorem part_bbfk : scan (.fork initial deck) 14 f_bbfk 4 10511 1160 = true := by decide +kernel
theorem part_bbfl : scan (.fork initial deck) 14 f_bbfl 4 11511 1161 = true := by decide +kernel
theorem part_bbfo : scan (.fork initial deck) 14 f_bbfo 4 14511 1164 = true := by decide +kernel
theorem part_bbf : scan (.fork initial deck) 15 f_bbf 3 511 115 = true := by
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
    · exact part_bbfg
  · apply takeCell
    · decide +kernel
    · exact part_bbfh
  · apply takeCell
    · decide +kernel
    · exact part_bbfi
  · apply takeCell
    · decide +kernel
    · exact part_bbfj
  · apply takeCell
    · decide +kernel
    · exact part_bbfk
  · apply takeCell
    · decide +kernel
    · exact part_bbfl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbgh : scan (.fork initial deck) 14 f_bbgh 4 7611 1167 = true := by decide +kernel
theorem part_bbgk : scan (.fork initial deck) 14 f_bbgk 4 10611 1170 = true := by decide +kernel
theorem part_bbgm : scan (.fork initial deck) 14 f_bbgm 4 12611 1172 = true := by decide +kernel
theorem part_bbgo : scan (.fork initial deck) 14 f_bbgo 4 14611 1174 = true := by decide +kernel
theorem part_bbg : scan (.fork initial deck) 15 f_bbg 3 611 116 = true := by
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
    · exact part_bbgh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbgm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bbgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bbh : scan (.fork initial deck) 15 f_bbh 3 711 117 = true := by decide +kernel
theorem part_bbi : scan (.fork initial deck) 15 f_bbi 3 811 118 = true := by decide +kernel
theorem part_bbj : scan (.fork initial deck) 15 f_bbj 3 911 119 = true := by decide +kernel
theorem part_bbk : scan (.fork initial deck) 15 f_bbk 3 1011 120 = true := by decide +kernel
theorem part_bb : scan (.fork initial deck) 16 f_bb 2 11 11 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bba
  · apply takeCell
    · decide +kernel
    · exact part_bbb
  · apply takeCell
    · decide +kernel
    · exact part_bbc
  · apply takeCell
    · decide +kernel
    · exact part_bbd
  · apply takeCell
    · decide +kernel
    · exact part_bbe
  · apply takeCell
    · decide +kernel
    · exact part_bbf
  · apply takeCell
    · decide +kernel
    · exact part_bbg
  · apply takeCell
    · decide +kernel
    · exact part_bbh
  · apply takeCell
    · decide +kernel
    · exact part_bbi
  · apply takeCell
    · decide +kernel
    · exact part_bbj
  · apply takeCell
    · decide +kernel
    · exact part_bbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bca : scan (.fork initial deck) 15 f_bca 3 21 120 = true := by decide +kernel
theorem part_bcb : scan (.fork initial deck) 15 f_bcb 3 121 121 = true := by decide +kernel
theorem part_bccc : scan (.fork initial deck) 14 f_bccc 4 2221 1222 = true := by decide +kernel
theorem part_bccd : scan (.fork initial deck) 14 f_bccd 4 3221 1223 = true := by decide +kernel
theorem part_bcce : scan (.fork initial deck) 14 f_bcce 4 4221 1224 = true := by decide +kernel
theorem part_bccf : scan (.fork initial deck) 14 f_bccf 4 5221 1225 = true := by decide +kernel
theorem part_bcch : scan (.fork initial deck) 14 f_bcch 4 7221 1227 = true := by decide +kernel
theorem part_bcck : scan (.fork initial deck) 14 f_bcck 4 10221 1230 = true := by decide +kernel
theorem part_bcc : scan (.fork initial deck) 15 f_bcc 3 221 122 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bccc
  · apply takeCell
    · decide +kernel
    · exact part_bccd
  · apply takeCell
    · decide +kernel
    · exact part_bcce
  · apply takeCell
    · decide +kernel
    · exact part_bccf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcch
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bcdc : scan (.fork initial deck) 14 f_bcdc 4 2321 1232 = true := by decide +kernel
theorem part_bcdd : scan (.fork initial deck) 14 f_bcdd 4 3321 1233 = true := by decide +kernel
theorem part_bcde : scan (.fork initial deck) 14 f_bcde 4 4321 1234 = true := by decide +kernel
theorem part_bcdf : scan (.fork initial deck) 14 f_bcdf 4 5321 1235 = true := by decide +kernel
theorem part_bcdg : scan (.fork initial deck) 14 f_bcdg 4 6321 1236 = true := by decide +kernel
theorem part_bcdh : scan (.fork initial deck) 14 f_bcdh 4 7321 1237 = true := by decide +kernel
theorem part_bcdj : scan (.fork initial deck) 14 f_bcdj 4 9321 1239 = true := by decide +kernel
theorem part_bcdk : scan (.fork initial deck) 14 f_bcdk 4 10321 1240 = true := by decide +kernel
theorem part_bcd : scan (.fork initial deck) 15 f_bcd 3 321 123 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcdc
  · apply takeCell
    · decide +kernel
    · exact part_bcdd
  · apply takeCell
    · decide +kernel
    · exact part_bcde
  · apply takeCell
    · decide +kernel
    · exact part_bcdf
  · apply takeCell
    · decide +kernel
    · exact part_bcdg
  · apply takeCell
    · decide +kernel
    · exact part_bcdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcdj
  · apply takeCell
    · decide +kernel
    · exact part_bcdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bced : scan (.fork initial deck) 14 f_bced 4 3421 1243 = true := by decide +kernel
theorem part_bcee : scan (.fork initial deck) 14 f_bcee 4 4421 1244 = true := by decide +kernel
theorem part_bcef : scan (.fork initial deck) 14 f_bcef 4 5421 1245 = true := by decide +kernel
theorem part_bceg : scan (.fork initial deck) 14 f_bceg 4 6421 1246 = true := by decide +kernel
theorem part_bceh : scan (.fork initial deck) 14 f_bceh 4 7421 1247 = true := by decide +kernel
theorem part_bcei : scan (.fork initial deck) 14 f_bcei 4 8421 1248 = true := by decide +kernel
theorem part_bcej : scan (.fork initial deck) 14 f_bcej 4 9421 1249 = true := by decide +kernel
theorem part_bcek : scan (.fork initial deck) 14 f_bcek 4 10421 1250 = true := by decide +kernel
theorem part_bcem : scan (.fork initial deck) 14 f_bcem 4 12421 1252 = true := by decide +kernel
theorem part_bcen : scan (.fork initial deck) 14 f_bcen 4 13421 1253 = true := by decide +kernel
theorem part_bce : scan (.fork initial deck) 15 f_bce 3 421 124 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bced
  · apply takeCell
    · decide +kernel
    · exact part_bcee
  · apply takeCell
    · decide +kernel
    · exact part_bcef
  · apply takeCell
    · decide +kernel
    · exact part_bceg
  · apply takeCell
    · decide +kernel
    · exact part_bceh
  · apply takeCell
    · decide +kernel
    · exact part_bcei
  · apply takeCell
    · decide +kernel
    · exact part_bcej
  · apply takeCell
    · decide +kernel
    · exact part_bcek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcem
  · apply takeCell
    · decide +kernel
    · exact part_bcen
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bcfe : scan (.fork initial deck) 14 f_bcfe 4 4521 1254 = true := by decide +kernel
theorem part_bcff : scan (.fork initial deck) 14 f_bcff 4 5521 1255 = true := by decide +kernel
theorem part_bcfg : scan (.fork initial deck) 14 f_bcfg 4 6521 1256 = true := by decide +kernel
theorem part_bcfh : scan (.fork initial deck) 14 f_bcfh 4 7521 1257 = true := by decide +kernel
theorem part_bcfk : scan (.fork initial deck) 14 f_bcfk 4 10521 1260 = true := by decide +kernel
theorem part_bcf : scan (.fork initial deck) 15 f_bcf 3 521 125 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcfe
  · apply takeCell
    · decide +kernel
    · exact part_bcff
  · apply takeCell
    · decide +kernel
    · exact part_bcfg
  · apply takeCell
    · decide +kernel
    · exact part_bcfh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bcg : scan (.fork initial deck) 15 f_bcg 3 621 126 = true := by decide +kernel
theorem part_bchh : scan (.fork initial deck) 14 f_bchh 4 7721 1277 = true := by decide +kernel
theorem part_bchi : scan (.fork initial deck) 14 f_bchi 4 8721 1278 = true := by decide +kernel
theorem part_bchj : scan (.fork initial deck) 14 f_bchj 4 9721 1279 = true := by decide +kernel
theorem part_bchk : scan (.fork initial deck) 14 f_bchk 4 10721 1280 = true := by decide +kernel
theorem part_bchm : scan (.fork initial deck) 14 f_bchm 4 12721 1282 = true := by decide +kernel
theorem part_bcho : scan (.fork initial deck) 14 f_bcho 4 14721 1284 = true := by decide +kernel
theorem part_bchp : scan (.fork initial deck) 14 f_bchp 4 15721 1285 = true := by decide +kernel
theorem part_bch : scan (.fork initial deck) 15 f_bch 3 721 127 = true := by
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
    · exact part_bchh
  · apply takeCell
    · decide +kernel
    · exact part_bchi
  · apply takeCell
    · decide +kernel
    · exact part_bchj
  · apply takeCell
    · decide +kernel
    · exact part_bchk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bchm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcho
  · apply takeCell
    · decide +kernel
    · exact part_bchp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bcih : scan (.fork initial deck) 14 f_bcih 4 7821 1287 = true := by decide +kernel
theorem part_bcii : scan (.fork initial deck) 14 f_bcii 4 8821 1288 = true := by decide +kernel
theorem part_bcij : scan (.fork initial deck) 14 f_bcij 4 9821 1289 = true := by decide +kernel
theorem part_bcik : scan (.fork initial deck) 14 f_bcik 4 10821 1290 = true := by decide +kernel
theorem part_bcin : scan (.fork initial deck) 14 f_bcin 4 13821 1293 = true := by decide +kernel
theorem part_bcio : scan (.fork initial deck) 14 f_bcio 4 14821 1294 = true := by decide +kernel
theorem part_bcip : scan (.fork initial deck) 14 f_bcip 4 15821 1295 = true := by decide +kernel
theorem part_bciq : scan (.fork initial deck) 14 f_bciq 4 16821 1296 = true := by decide +kernel
theorem part_bcir : scan (.fork initial deck) 14 f_bcir 4 17821 1297 = true := by decide +kernel
theorem part_bci : scan (.fork initial deck) 15 f_bci 3 821 128 = true := by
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
    · exact part_bcih
  · apply takeCell
    · decide +kernel
    · exact part_bcii
  · apply takeCell
    · decide +kernel
    · exact part_bcij
  · apply takeCell
    · decide +kernel
    · exact part_bcik
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcin
  · apply takeCell
    · decide +kernel
    · exact part_bcio
  · apply takeCell
    · decide +kernel
    · exact part_bcip
  · apply takeCell
    · decide +kernel
    · exact part_bciq
  · apply takeCell
    · decide +kernel
    · exact part_bcir
  · decide +kernel

theorem part_bcji : scan (.fork initial deck) 14 f_bcji 4 8921 1298 = true := by decide +kernel
theorem part_bcjj : scan (.fork initial deck) 14 f_bcjj 4 9921 1299 = true := by decide +kernel
theorem part_bcjk : scan (.fork initial deck) 14 f_bcjk 4 10921 1300 = true := by decide +kernel
theorem part_bcjl : scan (.fork initial deck) 14 f_bcjl 4 11921 1301 = true := by decide +kernel
theorem part_bcjm : scan (.fork initial deck) 14 f_bcjm 4 12921 1302 = true := by decide +kernel
theorem part_bcjn : scan (.fork initial deck) 14 f_bcjn 4 13921 1303 = true := by decide +kernel
theorem part_bcjp : scan (.fork initial deck) 14 f_bcjp 4 15921 1305 = true := by decide +kernel
theorem part_bcjq : scan (.fork initial deck) 14 f_bcjq 4 16921 1306 = true := by decide +kernel
theorem part_bcjr : scan (.fork initial deck) 14 f_bcjr 4 17921 1307 = true := by decide +kernel
theorem part_bcjs : scan (.fork initial deck) 14 f_bcjs 4 18921 1308 = true := by decide +kernel
theorem part_bcj : scan (.fork initial deck) 15 f_bcj 3 921 129 = true := by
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
    · exact part_bcji
  · apply takeCell
    · decide +kernel
    · exact part_bcjj
  · apply takeCell
    · decide +kernel
    · exact part_bcjk
  · apply takeCell
    · decide +kernel
    · exact part_bcjl
  · apply takeCell
    · decide +kernel
    · exact part_bcjm
  · apply takeCell
    · decide +kernel
    · exact part_bcjn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcjp
  · apply takeCell
    · decide +kernel
    · exact part_bcjq
  · apply takeCell
    · decide +kernel
    · exact part_bcjr
  · apply takeCell
    · decide +kernel
    · exact part_bcjs

theorem part_bckk : scan (.fork initial deck) 14 f_bckk 4 11021 1310 = true := by decide +kernel
theorem part_bckl : scan (.fork initial deck) 14 f_bckl 4 12021 1311 = true := by decide +kernel
theorem part_bckm : scan (.fork initial deck) 14 f_bckm 4 13021 1312 = true := by decide +kernel
theorem part_bckn : scan (.fork initial deck) 14 f_bckn 4 14021 1313 = true := by decide +kernel
theorem part_bcko : scan (.fork initial deck) 14 f_bcko 4 15021 1314 = true := by decide +kernel
theorem part_bcks : scan (.fork initial deck) 14 f_bcks 4 19021 1318 = true := by decide +kernel
theorem part_bck : scan (.fork initial deck) 15 f_bck 3 1021 130 = true := by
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
    · exact part_bckk
  · apply takeCell
    · decide +kernel
    · exact part_bckl
  · apply takeCell
    · decide +kernel
    · exact part_bckm
  · apply takeCell
    · decide +kernel
    · exact part_bckn
  · apply takeCell
    · decide +kernel
    · exact part_bcko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bcks

theorem part_bcl : scan (.fork initial deck) 15 f_bcl 3 1121 131 = true := by decide +kernel
theorem part_bc : scan (.fork initial deck) 16 f_bc 2 21 12 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bca
  · apply takeCell
    · decide +kernel
    · exact part_bcb
  · apply takeCell
    · decide +kernel
    · exact part_bcc
  · apply takeCell
    · decide +kernel
    · exact part_bcd
  · apply takeCell
    · decide +kernel
    · exact part_bce
  · apply takeCell
    · decide +kernel
    · exact part_bcf
  · apply takeCell
    · decide +kernel
    · exact part_bcg
  · apply takeCell
    · decide +kernel
    · exact part_bch
  · apply takeCell
    · decide +kernel
    · exact part_bci
  · apply takeCell
    · decide +kernel
    · exact part_bcj
  · apply takeCell
    · decide +kernel
    · exact part_bck
  · apply takeCell
    · decide +kernel
    · exact part_bcl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bda : scan (.fork initial deck) 15 f_bda 3 31 130 = true := by decide +kernel
theorem part_bdb : scan (.fork initial deck) 15 f_bdb 3 131 131 = true := by decide +kernel
theorem part_bdcaa : scan (.fork initial deck) 13 f_bdcaa 5 231 13200 = true := by decide +kernel
theorem part_bdcab : scan (.fork initial deck) 13 f_bdcab 5 10231 13201 = true := by decide +kernel
theorem part_bdcac : scan (.fork initial deck) 13 f_bdcac 5 20231 13202 = true := by decide +kernel
theorem part_bdcad : scan (.fork initial deck) 13 f_bdcad 5 30231 13203 = true := by decide +kernel
theorem part_bdcae : scan (.fork initial deck) 13 f_bdcae 5 40231 13204 = true := by decide +kernel
theorem part_bdca : scan (.fork initial deck) 14 f_bdca 4 231 1320 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bdcaa
  · apply takeCell
    · decide +kernel
    · exact part_bdcab
  · apply takeCell
    · decide +kernel
    · exact part_bdcac
  · apply takeCell
    · decide +kernel
    · exact part_bdcad
  · apply takeCell
    · decide +kernel
    · exact part_bdcae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdcb : scan (.fork initial deck) 14 f_bdcb 4 1231 1321 = true := by decide +kernel
theorem part_bdcc : scan (.fork initial deck) 14 f_bdcc 4 2231 1322 = true := by decide +kernel
theorem part_bdcd : scan (.fork initial deck) 14 f_bdcd 4 3231 1323 = true := by decide +kernel
theorem part_bdce : scan (.fork initial deck) 14 f_bdce 4 4231 1324 = true := by decide +kernel
theorem part_bdcf : scan (.fork initial deck) 14 f_bdcf 4 5231 1325 = true := by decide +kernel
theorem part_bdcg : scan (.fork initial deck) 14 f_bdcg 4 6231 1326 = true := by decide +kernel
theorem part_bdch : scan (.fork initial deck) 14 f_bdch 4 7231 1327 = true := by decide +kernel
theorem part_bdci : scan (.fork initial deck) 14 f_bdci 4 8231 1328 = true := by decide +kernel
theorem part_bdcj : scan (.fork initial deck) 14 f_bdcj 4 9231 1329 = true := by decide +kernel
theorem part_bdc : scan (.fork initial deck) 15 f_bdc 3 231 132 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bdca
  · apply takeCell
    · decide +kernel
    · exact part_bdcb
  · apply takeCell
    · decide +kernel
    · exact part_bdcc
  · apply takeCell
    · decide +kernel
    · exact part_bdcd
  · apply takeCell
    · decide +kernel
    · exact part_bdce
  · apply takeCell
    · decide +kernel
    · exact part_bdcf
  · apply takeCell
    · decide +kernel
    · exact part_bdcg
  · apply takeCell
    · decide +kernel
    · exact part_bdch
  · apply takeCell
    · decide +kernel
    · exact part_bdci
  · apply takeCell
    · decide +kernel
    · exact part_bdcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdda : scan (.fork initial deck) 14 f_bdda 4 331 1330 = true := by decide +kernel
theorem part_bddb : scan (.fork initial deck) 14 f_bddb 4 1331 1331 = true := by decide +kernel
theorem part_bddc : scan (.fork initial deck) 14 f_bddc 4 2331 1332 = true := by decide +kernel
theorem part_bddd : scan (.fork initial deck) 14 f_bddd 4 3331 1333 = true := by decide +kernel
theorem part_bdde : scan (.fork initial deck) 14 f_bdde 4 4331 1334 = true := by decide +kernel
theorem part_bddf : scan (.fork initial deck) 14 f_bddf 4 5331 1335 = true := by decide +kernel
theorem part_bddg : scan (.fork initial deck) 14 f_bddg 4 6331 1336 = true := by decide +kernel
theorem part_bddh : scan (.fork initial deck) 14 f_bddh 4 7331 1337 = true := by decide +kernel
theorem part_bddi : scan (.fork initial deck) 14 f_bddi 4 8331 1338 = true := by decide +kernel
theorem part_bddj : scan (.fork initial deck) 14 f_bddj 4 9331 1339 = true := by decide +kernel
theorem part_bddkj : scan (.fork initial deck) 13 f_bddkj 5 100331 13409 = true := by decide +kernel
theorem part_bddkk : scan (.fork initial deck) 13 f_bddkk 5 110331 13410 = true := by decide +kernel
theorem part_bddkl : scan (.fork initial deck) 13 f_bddkl 5 120331 13411 = true := by decide +kernel
theorem part_bddkm : scan (.fork initial deck) 13 f_bddkm 5 130331 13412 = true := by decide +kernel
theorem part_bddkp : scan (.fork initial deck) 13 f_bddkp 5 160331 13415 = true := by decide +kernel
theorem part_bddkr : scan (.fork initial deck) 13 f_bddkr 5 180331 13417 = true := by decide +kernel
theorem part_bddk : scan (.fork initial deck) 14 f_bddk 4 10331 1340 = true := by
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
    · exact part_bddkj
  · apply takeCell
    · decide +kernel
    · exact part_bddkk
  · apply takeCell
    · decide +kernel
    · exact part_bddkl
  · apply takeCell
    · decide +kernel
    · exact part_bddkm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bddkp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bddkr
  · decide +kernel

theorem part_bddl : scan (.fork initial deck) 14 f_bddl 4 11331 1341 = true := by decide +kernel
theorem part_bdd : scan (.fork initial deck) 15 f_bdd 3 331 133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bdda
  · apply takeCell
    · decide +kernel
    · exact part_bddb
  · apply takeCell
    · decide +kernel
    · exact part_bddc
  · apply takeCell
    · decide +kernel
    · exact part_bddd
  · apply takeCell
    · decide +kernel
    · exact part_bdde
  · apply takeCell
    · decide +kernel
    · exact part_bddf
  · apply takeCell
    · decide +kernel
    · exact part_bddg
  · apply takeCell
    · decide +kernel
    · exact part_bddh
  · apply takeCell
    · decide +kernel
    · exact part_bddi
  · apply takeCell
    · decide +kernel
    · exact part_bddj
  · apply takeCell
    · decide +kernel
    · exact part_bddk
  · apply takeCell
    · decide +kernel
    · exact part_bddl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdec : scan (.fork initial deck) 14 f_bdec 4 2431 1342 = true := by decide +kernel
theorem part_bded : scan (.fork initial deck) 14 f_bded 4 3431 1343 = true := by decide +kernel
theorem part_bdee : scan (.fork initial deck) 14 f_bdee 4 4431 1344 = true := by decide +kernel
theorem part_bdef : scan (.fork initial deck) 14 f_bdef 4 5431 1345 = true := by decide +kernel
theorem part_bdegd : scan (.fork initial deck) 13 f_bdegd 5 36431 13463 = true := by decide +kernel
theorem part_bdegg : scan (.fork initial deck) 13 f_bdegg 5 66431 13466 = true := by decide +kernel
theorem part_bdegh : scan (.fork initial deck) 13 f_bdegh 5 76431 13467 = true := by decide +kernel
theorem part_bdegi : scan (.fork initial deck) 13 f_bdegi 5 86431 13468 = true := by decide +kernel
theorem part_bdegj : scan (.fork initial deck) 13 f_bdegj 5 96431 13469 = true := by decide +kernel
theorem part_bdeg : scan (.fork initial deck) 14 f_bdeg 4 6431 1346 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdegd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdegg
  · apply takeCell
    · decide +kernel
    · exact part_bdegh
  · apply takeCell
    · decide +kernel
    · exact part_bdegi
  · apply takeCell
    · decide +kernel
    · exact part_bdegj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdehh : scan (.fork initial deck) 13 f_bdehh 5 77431 13477 = true := by decide +kernel
theorem part_bdehi : scan (.fork initial deck) 13 f_bdehi 5 87431 13478 = true := by decide +kernel
theorem part_bdehj : scan (.fork initial deck) 13 f_bdehj 5 97431 13479 = true := by decide +kernel
theorem part_bdehk : scan (.fork initial deck) 13 f_bdehk 5 107431 13480 = true := by decide +kernel
theorem part_bdehn : scan (.fork initial deck) 13 f_bdehn 5 137431 13483 = true := by decide +kernel
theorem part_bdeh : scan (.fork initial deck) 14 f_bdeh 4 7431 1347 = true := by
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
    · exact part_bdehh
  · apply takeCell
    · decide +kernel
    · exact part_bdehi
  · apply takeCell
    · decide +kernel
    · exact part_bdehj
  · apply takeCell
    · decide +kernel
    · exact part_bdehk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdehn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdei : scan (.fork initial deck) 14 f_bdei 4 8431 1348 = true := by decide +kernel
theorem part_bdej : scan (.fork initial deck) 14 f_bdej 4 9431 1349 = true := by decide +kernel
theorem part_bdek : scan (.fork initial deck) 14 f_bdek 4 10431 1350 = true := by decide +kernel
theorem part_bdel : scan (.fork initial deck) 14 f_bdel 4 11431 1351 = true := by decide +kernel
theorem part_bde : scan (.fork initial deck) 15 f_bde 3 431 134 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdec
  · apply takeCell
    · decide +kernel
    · exact part_bded
  · apply takeCell
    · decide +kernel
    · exact part_bdee
  · apply takeCell
    · decide +kernel
    · exact part_bdef
  · apply takeCell
    · decide +kernel
    · exact part_bdeg
  · apply takeCell
    · decide +kernel
    · exact part_bdeh
  · apply takeCell
    · decide +kernel
    · exact part_bdei
  · apply takeCell
    · decide +kernel
    · exact part_bdej
  · apply takeCell
    · decide +kernel
    · exact part_bdek
  · apply takeCell
    · decide +kernel
    · exact part_bdel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdfd : scan (.fork initial deck) 14 f_bdfd 4 3531 1353 = true := by decide +kernel
theorem part_bdfe : scan (.fork initial deck) 14 f_bdfe 4 4531 1354 = true := by decide +kernel
theorem part_bdff : scan (.fork initial deck) 14 f_bdff 4 5531 1355 = true := by decide +kernel
theorem part_bdfg : scan (.fork initial deck) 14 f_bdfg 4 6531 1356 = true := by decide +kernel
theorem part_bdfhe : scan (.fork initial deck) 13 f_bdfhe 5 47531 13574 = true := by decide +kernel
theorem part_bdfhf : scan (.fork initial deck) 13 f_bdfhf 5 57531 13575 = true := by decide +kernel
theorem part_bdfhg : scan (.fork initial deck) 13 f_bdfhg 5 67531 13576 = true := by decide +kernel
theorem part_bdfhh : scan (.fork initial deck) 13 f_bdfhh 5 77531 13577 = true := by decide +kernel
theorem part_bdfhi : scan (.fork initial deck) 13 f_bdfhi 5 87531 13578 = true := by decide +kernel
theorem part_bdfhj : scan (.fork initial deck) 13 f_bdfhj 5 97531 13579 = true := by decide +kernel
theorem part_bdfh : scan (.fork initial deck) 14 f_bdfh 4 7531 1357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdfhe
  · apply takeCell
    · decide +kernel
    · exact part_bdfhf
  · apply takeCell
    · decide +kernel
    · exact part_bdfhg
  · apply takeCell
    · decide +kernel
    · exact part_bdfhh
  · apply takeCell
    · decide +kernel
    · exact part_bdfhi
  · apply takeCell
    · decide +kernel
    · exact part_bdfhj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdfi : scan (.fork initial deck) 14 f_bdfi 4 8531 1358 = true := by decide +kernel
theorem part_bdfjm : scan (.fork initial deck) 13 f_bdfjm 5 129531 13602 = true := by decide +kernel
theorem part_bdfjn : scan (.fork initial deck) 13 f_bdfjn 5 139531 13603 = true := by decide +kernel
theorem part_bdfjo : scan (.fork initial deck) 13 f_bdfjo 5 149531 13604 = true := by decide +kernel
theorem part_bdfjp : scan (.fork initial deck) 13 f_bdfjp 5 159531 13605 = true := by decide +kernel
theorem part_bdfj : scan (.fork initial deck) 14 f_bdfj 4 9531 1359 = true := by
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
    · exact part_bdfjm
  · apply takeCell
    · decide +kernel
    · exact part_bdfjn
  · apply takeCell
    · decide +kernel
    · exact part_bdfjo
  · apply takeCell
    · decide +kernel
    · exact part_bdfjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdfk : scan (.fork initial deck) 14 f_bdfk 4 10531 1360 = true := by decide +kernel
theorem part_bdfl : scan (.fork initial deck) 14 f_bdfl 4 11531 1361 = true := by decide +kernel
theorem part_bdf : scan (.fork initial deck) 15 f_bdf 3 531 135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdfd
  · apply takeCell
    · decide +kernel
    · exact part_bdfe
  · apply takeCell
    · decide +kernel
    · exact part_bdff
  · apply takeCell
    · decide +kernel
    · exact part_bdfg
  · apply takeCell
    · decide +kernel
    · exact part_bdfh
  · apply takeCell
    · decide +kernel
    · exact part_bdfi
  · apply takeCell
    · decide +kernel
    · exact part_bdfj
  · apply takeCell
    · decide +kernel
    · exact part_bdfk
  · apply takeCell
    · decide +kernel
    · exact part_bdfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdge : scan (.fork initial deck) 14 f_bdge 4 4631 1364 = true := by decide +kernel
theorem part_bdgf : scan (.fork initial deck) 14 f_bdgf 4 5631 1365 = true := by decide +kernel
theorem part_bdgg : scan (.fork initial deck) 14 f_bdgg 4 6631 1366 = true := by decide +kernel
theorem part_bdgh : scan (.fork initial deck) 14 f_bdgh 4 7631 1367 = true := by decide +kernel
theorem part_bdgi : scan (.fork initial deck) 14 f_bdgi 4 8631 1368 = true := by decide +kernel
theorem part_bdgj : scan (.fork initial deck) 14 f_bdgj 4 9631 1369 = true := by decide +kernel
theorem part_bdgl : scan (.fork initial deck) 14 f_bdgl 4 11631 1371 = true := by decide +kernel
theorem part_bdgm : scan (.fork initial deck) 14 f_bdgm 4 12631 1372 = true := by decide +kernel
theorem part_bdg : scan (.fork initial deck) 15 f_bdg 3 631 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdge
  · apply takeCell
    · decide +kernel
    · exact part_bdgf
  · apply takeCell
    · decide +kernel
    · exact part_bdgg
  · apply takeCell
    · decide +kernel
    · exact part_bdgh
  · apply takeCell
    · decide +kernel
    · exact part_bdgi
  · apply takeCell
    · decide +kernel
    · exact part_bdgj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdgl
  · apply takeCell
    · decide +kernel
    · exact part_bdgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdhf : scan (.fork initial deck) 14 f_bdhf 4 5731 1375 = true := by decide +kernel
theorem part_bdhg : scan (.fork initial deck) 14 f_bdhg 4 6731 1376 = true := by decide +kernel
theorem part_bdhh : scan (.fork initial deck) 14 f_bdhh 4 7731 1377 = true := by decide +kernel
theorem part_bdhic : scan (.fork initial deck) 13 f_bdhic 5 28731 13782 = true := by decide +kernel
theorem part_bdhid : scan (.fork initial deck) 13 f_bdhid 5 38731 13783 = true := by decide +kernel
theorem part_bdhie : scan (.fork initial deck) 13 f_bdhie 5 48731 13784 = true := by decide +kernel
theorem part_bdhif : scan (.fork initial deck) 13 f_bdhif 5 58731 13785 = true := by decide +kernel
theorem part_bdhig : scan (.fork initial deck) 13 f_bdhig 5 68731 13786 = true := by decide +kernel
theorem part_bdhii : scan (.fork initial deck) 13 f_bdhii 5 88731 13788 = true := by decide +kernel
theorem part_bdhik : scan (.fork initial deck) 13 f_bdhik 5 108731 13790 = true := by decide +kernel
theorem part_bdhi : scan (.fork initial deck) 14 f_bdhi 4 8731 1378 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdhic
  · apply takeCell
    · decide +kernel
    · exact part_bdhid
  · apply takeCell
    · decide +kernel
    · exact part_bdhie
  · apply takeCell
    · decide +kernel
    · exact part_bdhif
  · apply takeCell
    · decide +kernel
    · exact part_bdhig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdhii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdhik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdhj : scan (.fork initial deck) 14 f_bdhj 4 9731 1379 = true := by decide +kernel
theorem part_bdhk : scan (.fork initial deck) 14 f_bdhk 4 10731 1380 = true := by decide +kernel
theorem part_bdhm : scan (.fork initial deck) 14 f_bdhm 4 12731 1382 = true := by decide +kernel
theorem part_bdhn : scan (.fork initial deck) 14 f_bdhn 4 13731 1383 = true := by decide +kernel
theorem part_bdho : scan (.fork initial deck) 14 f_bdho 4 14731 1384 = true := by decide +kernel
theorem part_bdhp : scan (.fork initial deck) 14 f_bdhp 4 15731 1385 = true := by decide +kernel
theorem part_bdh : scan (.fork initial deck) 15 f_bdh 3 731 137 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdhf
  · apply takeCell
    · decide +kernel
    · exact part_bdhg
  · apply takeCell
    · decide +kernel
    · exact part_bdhh
  · apply takeCell
    · decide +kernel
    · exact part_bdhi
  · apply takeCell
    · decide +kernel
    · exact part_bdhj
  · apply takeCell
    · decide +kernel
    · exact part_bdhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdhm
  · apply takeCell
    · decide +kernel
    · exact part_bdhn
  · apply takeCell
    · decide +kernel
    · exact part_bdho
  · apply takeCell
    · decide +kernel
    · exact part_bdhp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdia : scan (.fork initial deck) 14 f_bdia 4 831 1380 = true := by decide +kernel
theorem part_bdib : scan (.fork initial deck) 14 f_bdib 4 1831 1381 = true := by decide +kernel
theorem part_bdic : scan (.fork initial deck) 14 f_bdic 4 2831 1382 = true := by decide +kernel
theorem part_bdif : scan (.fork initial deck) 14 f_bdif 4 5831 1385 = true := by decide +kernel
theorem part_bdig : scan (.fork initial deck) 14 f_bdig 4 6831 1386 = true := by decide +kernel
theorem part_bdih : scan (.fork initial deck) 14 f_bdih 4 7831 1387 = true := by decide +kernel
theorem part_bdii : scan (.fork initial deck) 14 f_bdii 4 8831 1388 = true := by decide +kernel
theorem part_bdij : scan (.fork initial deck) 14 f_bdij 4 9831 1389 = true := by decide +kernel
theorem part_bdik : scan (.fork initial deck) 14 f_bdik 4 10831 1390 = true := by decide +kernel
theorem part_bdim : scan (.fork initial deck) 14 f_bdim 4 12831 1392 = true := by decide +kernel
theorem part_bdin : scan (.fork initial deck) 14 f_bdin 4 13831 1393 = true := by decide +kernel
theorem part_bdio : scan (.fork initial deck) 14 f_bdio 4 14831 1394 = true := by decide +kernel
theorem part_bdip : scan (.fork initial deck) 14 f_bdip 4 15831 1395 = true := by decide +kernel
theorem part_bdi : scan (.fork initial deck) 15 f_bdi 3 831 138 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bdia
  · apply takeCell
    · decide +kernel
    · exact part_bdib
  · apply takeCell
    · decide +kernel
    · exact part_bdic
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdif
  · apply takeCell
    · decide +kernel
    · exact part_bdig
  · apply takeCell
    · decide +kernel
    · exact part_bdih
  · apply takeCell
    · decide +kernel
    · exact part_bdii
  · apply takeCell
    · decide +kernel
    · exact part_bdij
  · apply takeCell
    · decide +kernel
    · exact part_bdik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdim
  · apply takeCell
    · decide +kernel
    · exact part_bdin
  · apply takeCell
    · decide +kernel
    · exact part_bdio
  · apply takeCell
    · decide +kernel
    · exact part_bdip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bdjh : scan (.fork initial deck) 14 f_bdjh 4 7931 1397 = true := by decide +kernel
theorem part_bdji : scan (.fork initial deck) 14 f_bdji 4 8931 1398 = true := by decide +kernel
theorem part_bdjj : scan (.fork initial deck) 14 f_bdjj 4 9931 1399 = true := by decide +kernel
theorem part_bdjk : scan (.fork initial deck) 14 f_bdjk 4 10931 1400 = true := by decide +kernel
theorem part_bdjl : scan (.fork initial deck) 14 f_bdjl 4 11931 1401 = true := by decide +kernel
theorem part_bdjm : scan (.fork initial deck) 14 f_bdjm 4 12931 1402 = true := by decide +kernel
theorem part_bdjn : scan (.fork initial deck) 14 f_bdjn 4 13931 1403 = true := by decide +kernel
theorem part_bdjo : scan (.fork initial deck) 14 f_bdjo 4 14931 1404 = true := by decide +kernel
theorem part_bdjp : scan (.fork initial deck) 14 f_bdjp 4 15931 1405 = true := by decide +kernel
theorem part_bdjq : scan (.fork initial deck) 14 f_bdjq 4 16931 1406 = true := by decide +kernel
theorem part_bdjr : scan (.fork initial deck) 14 f_bdjr 4 17931 1407 = true := by decide +kernel
theorem part_bdj : scan (.fork initial deck) 15 f_bdj 3 931 139 = true := by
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
    · exact part_bdjh
  · apply takeCell
    · decide +kernel
    · exact part_bdji
  · apply takeCell
    · decide +kernel
    · exact part_bdjj
  · apply takeCell
    · decide +kernel
    · exact part_bdjk
  · apply takeCell
    · decide +kernel
    · exact part_bdjl
  · apply takeCell
    · decide +kernel
    · exact part_bdjm
  · apply takeCell
    · decide +kernel
    · exact part_bdjn
  · apply takeCell
    · decide +kernel
    · exact part_bdjo
  · apply takeCell
    · decide +kernel
    · exact part_bdjp
  · apply takeCell
    · decide +kernel
    · exact part_bdjq
  · apply takeCell
    · decide +kernel
    · exact part_bdjr
  · decide +kernel

theorem part_bdkh : scan (.fork initial deck) 14 f_bdkh 4 8031 1407 = true := by decide +kernel
theorem part_bdkj : scan (.fork initial deck) 14 f_bdkj 4 10031 1409 = true := by decide +kernel
theorem part_bdkk : scan (.fork initial deck) 14 f_bdkk 4 11031 1410 = true := by decide +kernel
theorem part_bdkl : scan (.fork initial deck) 14 f_bdkl 4 12031 1411 = true := by decide +kernel
theorem part_bdkm : scan (.fork initial deck) 14 f_bdkm 4 13031 1412 = true := by decide +kernel
theorem part_bdko : scan (.fork initial deck) 14 f_bdko 4 15031 1414 = true := by decide +kernel
theorem part_bdkp : scan (.fork initial deck) 14 f_bdkp 4 16031 1415 = true := by decide +kernel
theorem part_bdkq : scan (.fork initial deck) 14 f_bdkq 4 17031 1416 = true := by decide +kernel
theorem part_bdkr : scan (.fork initial deck) 14 f_bdkr 4 18031 1417 = true := by decide +kernel
theorem part_bdk : scan (.fork initial deck) 15 f_bdk 3 1031 140 = true := by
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
    · exact part_bdkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdkj
  · apply takeCell
    · decide +kernel
    · exact part_bdkk
  · apply takeCell
    · decide +kernel
    · exact part_bdkl
  · apply takeCell
    · decide +kernel
    · exact part_bdkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bdko
  · apply takeCell
    · decide +kernel
    · exact part_bdkp
  · apply takeCell
    · decide +kernel
    · exact part_bdkq
  · apply takeCell
    · decide +kernel
    · exact part_bdkr
  · decide +kernel

theorem part_bdl : scan (.fork initial deck) 15 f_bdl 3 1131 141 = true := by decide +kernel
theorem part_bdm : scan (.fork initial deck) 15 f_bdm 3 1231 142 = true := by decide +kernel
theorem part_bd : scan (.fork initial deck) 16 f_bd 2 31 13 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bda
  · apply takeCell
    · decide +kernel
    · exact part_bdb
  · apply takeCell
    · decide +kernel
    · exact part_bdc
  · apply takeCell
    · decide +kernel
    · exact part_bdd
  · apply takeCell
    · decide +kernel
    · exact part_bde
  · apply takeCell
    · decide +kernel
    · exact part_bdf
  · apply takeCell
    · decide +kernel
    · exact part_bdg
  · apply takeCell
    · decide +kernel
    · exact part_bdh
  · apply takeCell
    · decide +kernel
    · exact part_bdi
  · apply takeCell
    · decide +kernel
    · exact part_bdj
  · apply takeCell
    · decide +kernel
    · exact part_bdk
  · apply takeCell
    · decide +kernel
    · exact part_bdl
  · apply takeCell
    · decide +kernel
    · exact part_bdm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bea : scan (.fork initial deck) 15 f_bea 3 41 140 = true := by decide +kernel
theorem part_beb : scan (.fork initial deck) 15 f_beb 3 141 141 = true := by decide +kernel
theorem part_becc : scan (.fork initial deck) 14 f_becc 4 2241 1422 = true := by decide +kernel
theorem part_becd : scan (.fork initial deck) 14 f_becd 4 3241 1423 = true := by decide +kernel
theorem part_bece : scan (.fork initial deck) 14 f_bece 4 4241 1424 = true := by decide +kernel
theorem part_becj : scan (.fork initial deck) 14 f_becj 4 9241 1429 = true := by decide +kernel
theorem part_becn : scan (.fork initial deck) 14 f_becn 4 13241 1433 = true := by decide +kernel
theorem part_bec : scan (.fork initial deck) 15 f_bec 3 241 142 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_becc
  · apply takeCell
    · decide +kernel
    · exact part_becd
  · apply takeCell
    · decide +kernel
    · exact part_bece
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_becj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_becn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_beda : scan (.fork initial deck) 14 f_beda 4 341 1430 = true := by decide +kernel
theorem part_bedb : scan (.fork initial deck) 14 f_bedb 4 1341 1431 = true := by decide +kernel
theorem part_bedd : scan (.fork initial deck) 14 f_bedd 4 3341 1433 = true := by decide +kernel
theorem part_bedee : scan (.fork initial deck) 13 f_bedee 5 44341 14344 = true := by decide +kernel
theorem part_bedej : scan (.fork initial deck) 13 f_bedej 5 94341 14349 = true := by decide +kernel
theorem part_bedek : scan (.fork initial deck) 13 f_bedek 5 104341 14350 = true := by decide +kernel
theorem part_bedel : scan (.fork initial deck) 13 f_bedel 5 114341 14351 = true := by decide +kernel
theorem part_bedem : scan (.fork initial deck) 13 f_bedem 5 124341 14352 = true := by decide +kernel
theorem part_bede : scan (.fork initial deck) 14 f_bede 4 4341 1434 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bedee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bedej
  · apply takeCell
    · decide +kernel
    · exact part_bedek
  · apply takeCell
    · decide +kernel
    · exact part_bedel
  · apply takeCell
    · decide +kernel
    · exact part_bedem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bedf : scan (.fork initial deck) 14 f_bedf 4 5341 1435 = true := by decide +kernel
theorem part_bedg : scan (.fork initial deck) 14 f_bedg 4 6341 1436 = true := by decide +kernel
theorem part_bedh : scan (.fork initial deck) 14 f_bedh 4 7341 1437 = true := by decide +kernel
theorem part_bedj : scan (.fork initial deck) 14 f_bedj 4 9341 1439 = true := by decide +kernel
theorem part_bed : scan (.fork initial deck) 15 f_bed 3 341 143 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_beda
  · apply takeCell
    · decide +kernel
    · exact part_bedb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bedd
  · apply takeCell
    · decide +kernel
    · exact part_bede
  · apply takeCell
    · decide +kernel
    · exact part_bedf
  · apply takeCell
    · decide +kernel
    · exact part_bedg
  · apply takeCell
    · decide +kernel
    · exact part_bedh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bedj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_beea : scan (.fork initial deck) 14 f_beea 4 441 1440 = true := by decide +kernel
theorem part_beeb : scan (.fork initial deck) 14 f_beeb 4 1441 1441 = true := by decide +kernel
theorem part_beec : scan (.fork initial deck) 14 f_beec 4 2441 1442 = true := by decide +kernel
theorem part_beed : scan (.fork initial deck) 14 f_beed 4 3441 1443 = true := by decide +kernel
theorem part_beee : scan (.fork initial deck) 14 f_beee 4 4441 1444 = true := by decide +kernel
theorem part_beef : scan (.fork initial deck) 14 f_beef 4 5441 1445 = true := by decide +kernel
theorem part_beeg : scan (.fork initial deck) 14 f_beeg 4 6441 1446 = true := by decide +kernel
theorem part_beeh : scan (.fork initial deck) 14 f_beeh 4 7441 1447 = true := by decide +kernel
theorem part_beei : scan (.fork initial deck) 14 f_beei 4 8441 1448 = true := by decide +kernel
theorem part_beej : scan (.fork initial deck) 14 f_beej 4 9441 1449 = true := by decide +kernel
theorem part_beek : scan (.fork initial deck) 14 f_beek 4 10441 1450 = true := by decide +kernel
theorem part_beel : scan (.fork initial deck) 14 f_beel 4 11441 1451 = true := by decide +kernel
theorem part_bee : scan (.fork initial deck) 15 f_bee 3 441 144 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_beea
  · apply takeCell
    · decide +kernel
    · exact part_beeb
  · apply takeCell
    · decide +kernel
    · exact part_beec
  · apply takeCell
    · decide +kernel
    · exact part_beed
  · apply takeCell
    · decide +kernel
    · exact part_beee
  · apply takeCell
    · decide +kernel
    · exact part_beef
  · apply takeCell
    · decide +kernel
    · exact part_beeg
  · apply takeCell
    · decide +kernel
    · exact part_beeh
  · apply takeCell
    · decide +kernel
    · exact part_beei
  · apply takeCell
    · decide +kernel
    · exact part_beej
  · apply takeCell
    · decide +kernel
    · exact part_beek
  · apply takeCell
    · decide +kernel
    · exact part_beel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_befb : scan (.fork initial deck) 14 f_befb 4 1541 1451 = true := by decide +kernel
theorem part_befc : scan (.fork initial deck) 14 f_befc 4 2541 1452 = true := by decide +kernel
theorem part_befd : scan (.fork initial deck) 14 f_befd 4 3541 1453 = true := by decide +kernel
theorem part_befe : scan (.fork initial deck) 14 f_befe 4 4541 1454 = true := by decide +kernel
theorem part_beff : scan (.fork initial deck) 14 f_beff 4 5541 1455 = true := by decide +kernel
theorem part_befh : scan (.fork initial deck) 14 f_befh 4 7541 1457 = true := by decide +kernel
theorem part_befi : scan (.fork initial deck) 14 f_befi 4 8541 1458 = true := by decide +kernel
theorem part_befj : scan (.fork initial deck) 14 f_befj 4 9541 1459 = true := by decide +kernel
theorem part_befk : scan (.fork initial deck) 14 f_befk 4 10541 1460 = true := by decide +kernel
theorem part_bef : scan (.fork initial deck) 15 f_bef 3 541 145 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_befb
  · apply takeCell
    · decide +kernel
    · exact part_befc
  · apply takeCell
    · decide +kernel
    · exact part_befd
  · apply takeCell
    · decide +kernel
    · exact part_befe
  · apply takeCell
    · decide +kernel
    · exact part_beff
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_befh
  · apply takeCell
    · decide +kernel
    · exact part_befi
  · apply takeCell
    · decide +kernel
    · exact part_befj
  · apply takeCell
    · decide +kernel
    · exact part_befk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_begc : scan (.fork initial deck) 14 f_begc 4 2641 1462 = true := by decide +kernel
theorem part_begd : scan (.fork initial deck) 14 f_begd 4 3641 1463 = true := by decide +kernel
theorem part_bege : scan (.fork initial deck) 14 f_bege 4 4641 1464 = true := by decide +kernel
theorem part_begf : scan (.fork initial deck) 14 f_begf 4 5641 1465 = true := by decide +kernel
theorem part_beggc : scan (.fork initial deck) 13 f_beggc 5 26641 14662 = true := by decide +kernel
theorem part_beggd : scan (.fork initial deck) 13 f_beggd 5 36641 14663 = true := by decide +kernel
theorem part_begge : scan (.fork initial deck) 13 f_begge 5 46641 14664 = true := by decide +kernel
theorem part_beggf : scan (.fork initial deck) 13 f_beggf 5 56641 14665 = true := by decide +kernel
theorem part_beggg : scan (.fork initial deck) 13 f_beggg 5 66641 14666 = true := by decide +kernel
theorem part_beggh : scan (.fork initial deck) 13 f_beggh 5 76641 14667 = true := by decide +kernel
theorem part_begg : scan (.fork initial deck) 14 f_begg 4 6641 1466 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_beggc
  · apply takeCell
    · decide +kernel
    · exact part_beggd
  · apply takeCell
    · decide +kernel
    · exact part_begge
  · apply takeCell
    · decide +kernel
    · exact part_beggf
  · apply takeCell
    · decide +kernel
    · exact part_beggg
  · apply takeCell
    · decide +kernel
    · exact part_beggh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_begh : scan (.fork initial deck) 14 f_begh 4 7641 1467 = true := by decide +kernel
theorem part_begi : scan (.fork initial deck) 14 f_begi 4 8641 1468 = true := by decide +kernel
theorem part_begj : scan (.fork initial deck) 14 f_begj 4 9641 1469 = true := by decide +kernel
theorem part_begk : scan (.fork initial deck) 14 f_begk 4 10641 1470 = true := by decide +kernel
theorem part_begl : scan (.fork initial deck) 14 f_begl 4 11641 1471 = true := by decide +kernel
theorem part_begm : scan (.fork initial deck) 14 f_begm 4 12641 1472 = true := by decide +kernel
theorem part_begn : scan (.fork initial deck) 14 f_begn 4 13641 1473 = true := by decide +kernel
theorem part_beg : scan (.fork initial deck) 15 f_beg 3 641 146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_begc
  · apply takeCell
    · decide +kernel
    · exact part_begd
  · apply takeCell
    · decide +kernel
    · exact part_bege
  · apply takeCell
    · decide +kernel
    · exact part_begf
  · apply takeCell
    · decide +kernel
    · exact part_begg
  · apply takeCell
    · decide +kernel
    · exact part_begh
  · apply takeCell
    · decide +kernel
    · exact part_begi
  · apply takeCell
    · decide +kernel
    · exact part_begj
  · apply takeCell
    · decide +kernel
    · exact part_begk
  · apply takeCell
    · decide +kernel
    · exact part_begl
  · apply takeCell
    · decide +kernel
    · exact part_begm
  · apply takeCell
    · decide +kernel
    · exact part_begn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_behe : scan (.fork initial deck) 14 f_behe 4 4741 1474 = true := by decide +kernel
theorem part_behf : scan (.fork initial deck) 14 f_behf 4 5741 1475 = true := by decide +kernel
theorem part_behg : scan (.fork initial deck) 14 f_behg 4 6741 1476 = true := by decide +kernel
theorem part_behh : scan (.fork initial deck) 14 f_behh 4 7741 1477 = true := by decide +kernel
theorem part_behi : scan (.fork initial deck) 14 f_behi 4 8741 1478 = true := by decide +kernel
theorem part_behj : scan (.fork initial deck) 14 f_behj 4 9741 1479 = true := by decide +kernel
theorem part_behk : scan (.fork initial deck) 14 f_behk 4 10741 1480 = true := by decide +kernel
theorem part_behl : scan (.fork initial deck) 14 f_behl 4 11741 1481 = true := by decide +kernel
theorem part_behm : scan (.fork initial deck) 14 f_behm 4 12741 1482 = true := by decide +kernel
theorem part_behn : scan (.fork initial deck) 14 f_behn 4 13741 1483 = true := by decide +kernel
theorem part_beh : scan (.fork initial deck) 15 f_beh 3 741 147 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_behe
  · apply takeCell
    · decide +kernel
    · exact part_behf
  · apply takeCell
    · decide +kernel
    · exact part_behg
  · apply takeCell
    · decide +kernel
    · exact part_behh
  · apply takeCell
    · decide +kernel
    · exact part_behi
  · apply takeCell
    · decide +kernel
    · exact part_behj
  · apply takeCell
    · decide +kernel
    · exact part_behk
  · apply takeCell
    · decide +kernel
    · exact part_behl
  · apply takeCell
    · decide +kernel
    · exact part_behm
  · apply takeCell
    · decide +kernel
    · exact part_behn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_beif : scan (.fork initial deck) 14 f_beif 4 5841 1485 = true := by decide +kernel
theorem part_beig : scan (.fork initial deck) 14 f_beig 4 6841 1486 = true := by decide +kernel
theorem part_beih : scan (.fork initial deck) 14 f_beih 4 7841 1487 = true := by decide +kernel
theorem part_beii : scan (.fork initial deck) 14 f_beii 4 8841 1488 = true := by decide +kernel
theorem part_beik : scan (.fork initial deck) 14 f_beik 4 10841 1490 = true := by decide +kernel
theorem part_beil : scan (.fork initial deck) 14 f_beil 4 11841 1491 = true := by decide +kernel
theorem part_beim : scan (.fork initial deck) 14 f_beim 4 12841 1492 = true := by decide +kernel
theorem part_bein : scan (.fork initial deck) 14 f_bein 4 13841 1493 = true := by decide +kernel
theorem part_beio : scan (.fork initial deck) 14 f_beio 4 14841 1494 = true := by decide +kernel
theorem part_bei : scan (.fork initial deck) 15 f_bei 3 841 148 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_beif
  · apply takeCell
    · decide +kernel
    · exact part_beig
  · apply takeCell
    · decide +kernel
    · exact part_beih
  · apply takeCell
    · decide +kernel
    · exact part_beii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_beik
  · apply takeCell
    · decide +kernel
    · exact part_beil
  · apply takeCell
    · decide +kernel
    · exact part_beim
  · apply takeCell
    · decide +kernel
    · exact part_bein
  · apply takeCell
    · decide +kernel
    · exact part_beio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bejg : scan (.fork initial deck) 14 f_bejg 4 6941 1496 = true := by decide +kernel
theorem part_bejh : scan (.fork initial deck) 14 f_bejh 4 7941 1497 = true := by decide +kernel
theorem part_beji : scan (.fork initial deck) 14 f_beji 4 8941 1498 = true := by decide +kernel
theorem part_bejj : scan (.fork initial deck) 14 f_bejj 4 9941 1499 = true := by decide +kernel
theorem part_bejk : scan (.fork initial deck) 14 f_bejk 4 10941 1500 = true := by decide +kernel
theorem part_bejl : scan (.fork initial deck) 14 f_bejl 4 11941 1501 = true := by decide +kernel
theorem part_bejm : scan (.fork initial deck) 14 f_bejm 4 12941 1502 = true := by decide +kernel
theorem part_bejo : scan (.fork initial deck) 14 f_bejo 4 14941 1504 = true := by decide +kernel
theorem part_bejp : scan (.fork initial deck) 14 f_bejp 4 15941 1505 = true := by decide +kernel
theorem part_bejq : scan (.fork initial deck) 14 f_bejq 4 16941 1506 = true := by decide +kernel
theorem part_bej : scan (.fork initial deck) 15 f_bej 3 941 149 = true := by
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
    · exact part_bejg
  · apply takeCell
    · decide +kernel
    · exact part_bejh
  · apply takeCell
    · decide +kernel
    · exact part_beji
  · apply takeCell
    · decide +kernel
    · exact part_bejj
  · apply takeCell
    · decide +kernel
    · exact part_bejk
  · apply takeCell
    · decide +kernel
    · exact part_bejl
  · apply takeCell
    · decide +kernel
    · exact part_bejm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bejo
  · apply takeCell
    · decide +kernel
    · exact part_bejp
  · apply takeCell
    · decide +kernel
    · exact part_bejq
  · decide +kernel
  · decide +kernel

theorem part_bekg : scan (.fork initial deck) 14 f_bekg 4 7041 1506 = true := by decide +kernel
theorem part_bekh : scan (.fork initial deck) 14 f_bekh 4 8041 1507 = true := by decide +kernel
theorem part_beki : scan (.fork initial deck) 14 f_beki 4 9041 1508 = true := by decide +kernel
theorem part_bekj : scan (.fork initial deck) 14 f_bekj 4 10041 1509 = true := by decide +kernel
theorem part_bekk : scan (.fork initial deck) 14 f_bekk 4 11041 1510 = true := by decide +kernel
theorem part_bekl : scan (.fork initial deck) 14 f_bekl 4 12041 1511 = true := by decide +kernel
theorem part_bekm : scan (.fork initial deck) 14 f_bekm 4 13041 1512 = true := by decide +kernel
theorem part_bekn : scan (.fork initial deck) 14 f_bekn 4 14041 1513 = true := by decide +kernel
theorem part_beko : scan (.fork initial deck) 14 f_beko 4 15041 1514 = true := by decide +kernel
theorem part_bek : scan (.fork initial deck) 15 f_bek 3 1041 150 = true := by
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
    · exact part_bekg
  · apply takeCell
    · decide +kernel
    · exact part_bekh
  · apply takeCell
    · decide +kernel
    · exact part_beki
  · apply takeCell
    · decide +kernel
    · exact part_bekj
  · apply takeCell
    · decide +kernel
    · exact part_bekk
  · apply takeCell
    · decide +kernel
    · exact part_bekl
  · apply takeCell
    · decide +kernel
    · exact part_bekm
  · apply takeCell
    · decide +kernel
    · exact part_bekn
  · apply takeCell
    · decide +kernel
    · exact part_beko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_belh : scan (.fork initial deck) 14 f_belh 4 8141 1517 = true := by decide +kernel
theorem part_beli : scan (.fork initial deck) 14 f_beli 4 9141 1518 = true := by decide +kernel
theorem part_belj : scan (.fork initial deck) 14 f_belj 4 10141 1519 = true := by decide +kernel
theorem part_belk : scan (.fork initial deck) 14 f_belk 4 11141 1520 = true := by decide +kernel
theorem part_bellc : scan (.fork initial deck) 13 f_bellc 5 32141 15212 = true := by decide +kernel
theorem part_bellk : scan (.fork initial deck) 13 f_bellk 5 112141 15220 = true := by decide +kernel
theorem part_belll : scan (.fork initial deck) 13 f_belll 5 122141 15221 = true := by decide +kernel
theorem part_bell : scan (.fork initial deck) 14 f_bell 4 12141 1521 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bellc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bellk
  · apply takeCell
    · decide +kernel
    · exact part_belll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_belm : scan (.fork initial deck) 14 f_belm 4 13141 1522 = true := by decide +kernel
theorem part_beln : scan (.fork initial deck) 14 f_beln 4 14141 1523 = true := by decide +kernel
theorem part_belo : scan (.fork initial deck) 14 f_belo 4 15141 1524 = true := by decide +kernel
theorem part_bel : scan (.fork initial deck) 15 f_bel 3 1141 151 = true := by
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
    · exact part_belh
  · apply takeCell
    · decide +kernel
    · exact part_beli
  · apply takeCell
    · decide +kernel
    · exact part_belj
  · apply takeCell
    · decide +kernel
    · exact part_belk
  · apply takeCell
    · decide +kernel
    · exact part_bell
  · apply takeCell
    · decide +kernel
    · exact part_belm
  · apply takeCell
    · decide +kernel
    · exact part_beln
  · apply takeCell
    · decide +kernel
    · exact part_belo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bemj : scan (.fork initial deck) 14 f_bemj 4 10241 1529 = true := by decide +kernel
theorem part_beml : scan (.fork initial deck) 14 f_beml 4 12241 1531 = true := by decide +kernel
theorem part_bemn : scan (.fork initial deck) 14 f_bemn 4 14241 1533 = true := by decide +kernel
theorem part_bemp : scan (.fork initial deck) 14 f_bemp 4 16241 1535 = true := by decide +kernel
theorem part_bemq : scan (.fork initial deck) 14 f_bemq 4 17241 1536 = true := by decide +kernel
theorem part_bemr : scan (.fork initial deck) 14 f_bemr 4 18241 1537 = true := by decide +kernel
theorem part_bems : scan (.fork initial deck) 14 f_bems 4 19241 1538 = true := by decide +kernel
theorem part_bem : scan (.fork initial deck) 15 f_bem 3 1241 152 = true := by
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
    · exact part_bemj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_beml
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bemn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bemp
  · apply takeCell
    · decide +kernel
    · exact part_bemq
  · apply takeCell
    · decide +kernel
    · exact part_bemr
  · apply takeCell
    · decide +kernel
    · exact part_bems

theorem part_bena : scan (.fork initial deck) 14 f_bena 4 1341 1530 = true := by decide +kernel
theorem part_benbd : scan (.fork initial deck) 13 f_benbd 5 32341 15313 = true := by decide +kernel
theorem part_benbe : scan (.fork initial deck) 13 f_benbe 5 42341 15314 = true := by decide +kernel
theorem part_benbf : scan (.fork initial deck) 13 f_benbf 5 52341 15315 = true := by decide +kernel
theorem part_benbh : scan (.fork initial deck) 13 f_benbh 5 72341 15317 = true := by decide +kernel
theorem part_benbj : scan (.fork initial deck) 13 f_benbj 5 92341 15319 = true := by decide +kernel
theorem part_benbk : scan (.fork initial deck) 13 f_benbk 5 102341 15320 = true := by decide +kernel
theorem part_benb : scan (.fork initial deck) 14 f_benb 4 2341 1531 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_benbd
  · apply takeCell
    · decide +kernel
    · exact part_benbe
  · apply takeCell
    · decide +kernel
    · exact part_benbf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_benbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_benbj
  · apply takeCell
    · decide +kernel
    · exact part_benbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_benc : scan (.fork initial deck) 14 f_benc 4 3341 1532 = true := by decide +kernel
theorem part_bend : scan (.fork initial deck) 14 f_bend 4 4341 1533 = true := by decide +kernel
theorem part_benf : scan (.fork initial deck) 14 f_benf 4 6341 1535 = true := by decide +kernel
theorem part_beng : scan (.fork initial deck) 14 f_beng 4 7341 1536 = true := by decide +kernel
theorem part_ben : scan (.fork initial deck) 15 f_ben 3 1341 153 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bena
  · apply takeCell
    · decide +kernel
    · exact part_benb
  · apply takeCell
    · decide +kernel
    · exact part_benc
  · apply takeCell
    · decide +kernel
    · exact part_bend
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_benf
  · apply takeCell
    · decide +kernel
    · exact part_beng
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_be : scan (.fork initial deck) 16 f_be 2 41 14 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bea
  · apply takeCell
    · decide +kernel
    · exact part_beb
  · apply takeCell
    · decide +kernel
    · exact part_bec
  · apply takeCell
    · decide +kernel
    · exact part_bed
  · apply takeCell
    · decide +kernel
    · exact part_bee
  · apply takeCell
    · decide +kernel
    · exact part_bef
  · apply takeCell
    · decide +kernel
    · exact part_beg
  · apply takeCell
    · decide +kernel
    · exact part_beh
  · apply takeCell
    · decide +kernel
    · exact part_bei
  · apply takeCell
    · decide +kernel
    · exact part_bej
  · apply takeCell
    · decide +kernel
    · exact part_bek
  · apply takeCell
    · decide +kernel
    · exact part_bel
  · apply takeCell
    · decide +kernel
    · exact part_bem
  · apply takeCell
    · decide +kernel
    · exact part_ben
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfa : scan (.fork initial deck) 15 f_bfa 3 51 150 = true := by decide +kernel
theorem part_bfba : scan (.fork initial deck) 14 f_bfba 4 151 1510 = true := by decide +kernel
theorem part_bfbb : scan (.fork initial deck) 14 f_bfbb 4 1151 1511 = true := by decide +kernel
theorem part_bfbc : scan (.fork initial deck) 14 f_bfbc 4 2151 1512 = true := by decide +kernel
theorem part_bfbf : scan (.fork initial deck) 14 f_bfbf 4 5151 1515 = true := by decide +kernel
theorem part_bfbg : scan (.fork initial deck) 14 f_bfbg 4 6151 1516 = true := by decide +kernel
theorem part_bfb : scan (.fork initial deck) 15 f_bfb 3 151 151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bfba
  · apply takeCell
    · decide +kernel
    · exact part_bfbb
  · apply takeCell
    · decide +kernel
    · exact part_bfbc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfbf
  · apply takeCell
    · decide +kernel
    · exact part_bfbg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfd : scan (.fork initial deck) 15 f_bfd 3 351 153 = true := by decide +kernel
theorem part_bfed : scan (.fork initial deck) 14 f_bfed 4 3451 1543 = true := by decide +kernel
theorem part_bfef : scan (.fork initial deck) 14 f_bfef 4 5451 1545 = true := by decide +kernel
theorem part_bfeg : scan (.fork initial deck) 14 f_bfeg 4 6451 1546 = true := by decide +kernel
theorem part_bfeh : scan (.fork initial deck) 14 f_bfeh 4 7451 1547 = true := by decide +kernel
theorem part_bfej : scan (.fork initial deck) 14 f_bfej 4 9451 1549 = true := by decide +kernel
theorem part_bfe : scan (.fork initial deck) 15 f_bfe 3 451 154 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfed
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfef
  · apply takeCell
    · decide +kernel
    · exact part_bfeg
  · apply takeCell
    · decide +kernel
    · exact part_bfeh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bffa : scan (.fork initial deck) 14 f_bffa 4 551 1550 = true := by decide +kernel
theorem part_bffb : scan (.fork initial deck) 14 f_bffb 4 1551 1551 = true := by decide +kernel
theorem part_bffc : scan (.fork initial deck) 14 f_bffc 4 2551 1552 = true := by decide +kernel
theorem part_bffd : scan (.fork initial deck) 14 f_bffd 4 3551 1553 = true := by decide +kernel
theorem part_bffe : scan (.fork initial deck) 14 f_bffe 4 4551 1554 = true := by decide +kernel
theorem part_bfff : scan (.fork initial deck) 14 f_bfff 4 5551 1555 = true := by decide +kernel
theorem part_bffgf : scan (.fork initial deck) 13 f_bffgf 5 56551 15565 = true := by decide +kernel
theorem part_bffgg : scan (.fork initial deck) 13 f_bffgg 5 66551 15566 = true := by decide +kernel
theorem part_bffgh : scan (.fork initial deck) 13 f_bffgh 5 76551 15567 = true := by decide +kernel
theorem part_bffgj : scan (.fork initial deck) 13 f_bffgj 5 96551 15569 = true := by decide +kernel
theorem part_bffgk : scan (.fork initial deck) 13 f_bffgk 5 106551 15570 = true := by decide +kernel
theorem part_bffg : scan (.fork initial deck) 14 f_bffg 4 6551 1556 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bffgf
  · apply takeCell
    · decide +kernel
    · exact part_bffgg
  · apply takeCell
    · decide +kernel
    · exact part_bffgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bffgj
  · apply takeCell
    · decide +kernel
    · exact part_bffgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bffhg : scan (.fork initial deck) 13 f_bffhg 5 67551 15576 = true := by decide +kernel
theorem part_bffhl : scan (.fork initial deck) 13 f_bffhl 5 117551 15581 = true := by decide +kernel
theorem part_bffhn : scan (.fork initial deck) 13 f_bffhn 5 137551 15583 = true := by decide +kernel
theorem part_bffh : scan (.fork initial deck) 14 f_bffh 4 7551 1557 = true := by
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
    · exact part_bffhg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bffhl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bffhn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bffi : scan (.fork initial deck) 14 f_bffi 4 8551 1558 = true := by decide +kernel
theorem part_bffj : scan (.fork initial deck) 14 f_bffj 4 9551 1559 = true := by decide +kernel
theorem part_bffk : scan (.fork initial deck) 14 f_bffk 4 10551 1560 = true := by decide +kernel
theorem part_bffl : scan (.fork initial deck) 14 f_bffl 4 11551 1561 = true := by decide +kernel
theorem part_bff : scan (.fork initial deck) 15 f_bff 3 551 155 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bffa
  · apply takeCell
    · decide +kernel
    · exact part_bffb
  · apply takeCell
    · decide +kernel
    · exact part_bffc
  · apply takeCell
    · decide +kernel
    · exact part_bffd
  · apply takeCell
    · decide +kernel
    · exact part_bffe
  · apply takeCell
    · decide +kernel
    · exact part_bfff
  · apply takeCell
    · decide +kernel
    · exact part_bffg
  · apply takeCell
    · decide +kernel
    · exact part_bffh
  · apply takeCell
    · decide +kernel
    · exact part_bffi
  · apply takeCell
    · decide +kernel
    · exact part_bffj
  · apply takeCell
    · decide +kernel
    · exact part_bffk
  · apply takeCell
    · decide +kernel
    · exact part_bffl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfga : scan (.fork initial deck) 14 f_bfga 4 651 1560 = true := by decide +kernel
theorem part_bfgb : scan (.fork initial deck) 14 f_bfgb 4 1651 1561 = true := by decide +kernel
theorem part_bfgc : scan (.fork initial deck) 14 f_bfgc 4 2651 1562 = true := by decide +kernel
theorem part_bfge : scan (.fork initial deck) 14 f_bfge 4 4651 1564 = true := by decide +kernel
theorem part_bfgfb : scan (.fork initial deck) 13 f_bfgfb 5 15651 15651 = true := by decide +kernel
theorem part_bfgfe : scan (.fork initial deck) 13 f_bfgfe 5 45651 15654 = true := by decide +kernel
theorem part_bfgff : scan (.fork initial deck) 13 f_bfgff 5 55651 15655 = true := by decide +kernel
theorem part_bfgfg : scan (.fork initial deck) 13 f_bfgfg 5 65651 15656 = true := by decide +kernel
theorem part_bfgfk : scan (.fork initial deck) 13 f_bfgfk 5 105651 15660 = true := by decide +kernel
theorem part_bfgfl : scan (.fork initial deck) 13 f_bfgfl 5 115651 15661 = true := by decide +kernel
theorem part_bfgf : scan (.fork initial deck) 14 f_bfgf 4 5651 1565 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfgfb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfgfe
  · apply takeCell
    · decide +kernel
    · exact part_bfgff
  · apply takeCell
    · decide +kernel
    · exact part_bfgfg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfgfk
  · apply takeCell
    · decide +kernel
    · exact part_bfgfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfgg : scan (.fork initial deck) 14 f_bfgg 4 6651 1566 = true := by decide +kernel
theorem part_bfgh : scan (.fork initial deck) 14 f_bfgh 4 7651 1567 = true := by decide +kernel
theorem part_bfgi : scan (.fork initial deck) 14 f_bfgi 4 8651 1568 = true := by decide +kernel
theorem part_bfgj : scan (.fork initial deck) 14 f_bfgj 4 9651 1569 = true := by decide +kernel
theorem part_bfgk : scan (.fork initial deck) 14 f_bfgk 4 10651 1570 = true := by decide +kernel
theorem part_bfgl : scan (.fork initial deck) 14 f_bfgl 4 11651 1571 = true := by decide +kernel
theorem part_bfgm : scan (.fork initial deck) 14 f_bfgm 4 12651 1572 = true := by decide +kernel
theorem part_bfg : scan (.fork initial deck) 15 f_bfg 3 651 156 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bfga
  · apply takeCell
    · decide +kernel
    · exact part_bfgb
  · apply takeCell
    · decide +kernel
    · exact part_bfgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfge
  · apply takeCell
    · decide +kernel
    · exact part_bfgf
  · apply takeCell
    · decide +kernel
    · exact part_bfgg
  · apply takeCell
    · decide +kernel
    · exact part_bfgh
  · apply takeCell
    · decide +kernel
    · exact part_bfgi
  · apply takeCell
    · decide +kernel
    · exact part_bfgj
  · apply takeCell
    · decide +kernel
    · exact part_bfgk
  · apply takeCell
    · decide +kernel
    · exact part_bfgl
  · apply takeCell
    · decide +kernel
    · exact part_bfgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfhc : scan (.fork initial deck) 14 f_bfhc 4 2751 1572 = true := by decide +kernel
theorem part_bfhd : scan (.fork initial deck) 14 f_bfhd 4 3751 1573 = true := by decide +kernel
theorem part_bfhe : scan (.fork initial deck) 14 f_bfhe 4 4751 1574 = true := by decide +kernel
theorem part_bfhf : scan (.fork initial deck) 14 f_bfhf 4 5751 1575 = true := by decide +kernel
theorem part_bfhg : scan (.fork initial deck) 14 f_bfhg 4 6751 1576 = true := by decide +kernel
theorem part_bfhh : scan (.fork initial deck) 14 f_bfhh 4 7751 1577 = true := by decide +kernel
theorem part_bfhi : scan (.fork initial deck) 14 f_bfhi 4 8751 1578 = true := by decide +kernel
theorem part_bfhj : scan (.fork initial deck) 14 f_bfhj 4 9751 1579 = true := by decide +kernel
theorem part_bfhk : scan (.fork initial deck) 14 f_bfhk 4 10751 1580 = true := by decide +kernel
theorem part_bfhm : scan (.fork initial deck) 14 f_bfhm 4 12751 1582 = true := by decide +kernel
theorem part_bfh : scan (.fork initial deck) 15 f_bfh 3 751 157 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfhc
  · apply takeCell
    · decide +kernel
    · exact part_bfhd
  · apply takeCell
    · decide +kernel
    · exact part_bfhe
  · apply takeCell
    · decide +kernel
    · exact part_bfhf
  · apply takeCell
    · decide +kernel
    · exact part_bfhg
  · apply takeCell
    · decide +kernel
    · exact part_bfhh
  · apply takeCell
    · decide +kernel
    · exact part_bfhi
  · apply takeCell
    · decide +kernel
    · exact part_bfhj
  · apply takeCell
    · decide +kernel
    · exact part_bfhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfhm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfie : scan (.fork initial deck) 14 f_bfie 4 4851 1584 = true := by decide +kernel
theorem part_bfif : scan (.fork initial deck) 14 f_bfif 4 5851 1585 = true := by decide +kernel
theorem part_bfig : scan (.fork initial deck) 14 f_bfig 4 6851 1586 = true := by decide +kernel
theorem part_bfih : scan (.fork initial deck) 14 f_bfih 4 7851 1587 = true := by decide +kernel
theorem part_bfii : scan (.fork initial deck) 14 f_bfii 4 8851 1588 = true := by decide +kernel
theorem part_bfij : scan (.fork initial deck) 14 f_bfij 4 9851 1589 = true := by decide +kernel
theorem part_bfik : scan (.fork initial deck) 14 f_bfik 4 10851 1590 = true := by decide +kernel
theorem part_bfil : scan (.fork initial deck) 14 f_bfil 4 11851 1591 = true := by decide +kernel
theorem part_bfim : scan (.fork initial deck) 14 f_bfim 4 12851 1592 = true := by decide +kernel
theorem part_bfin : scan (.fork initial deck) 14 f_bfin 4 13851 1593 = true := by decide +kernel
theorem part_bfi : scan (.fork initial deck) 15 f_bfi 3 851 158 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfie
  · apply takeCell
    · decide +kernel
    · exact part_bfif
  · apply takeCell
    · decide +kernel
    · exact part_bfig
  · apply takeCell
    · decide +kernel
    · exact part_bfih
  · apply takeCell
    · decide +kernel
    · exact part_bfii
  · apply takeCell
    · decide +kernel
    · exact part_bfij
  · apply takeCell
    · decide +kernel
    · exact part_bfik
  · apply takeCell
    · decide +kernel
    · exact part_bfil
  · apply takeCell
    · decide +kernel
    · exact part_bfim
  · apply takeCell
    · decide +kernel
    · exact part_bfin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfjf : scan (.fork initial deck) 14 f_bfjf 4 5951 1595 = true := by decide +kernel
theorem part_bfjg : scan (.fork initial deck) 14 f_bfjg 4 6951 1596 = true := by decide +kernel
theorem part_bfji : scan (.fork initial deck) 14 f_bfji 4 8951 1598 = true := by decide +kernel
theorem part_bfjj : scan (.fork initial deck) 14 f_bfjj 4 9951 1599 = true := by decide +kernel
theorem part_bfjk : scan (.fork initial deck) 14 f_bfjk 4 10951 1600 = true := by decide +kernel
theorem part_bfjl : scan (.fork initial deck) 14 f_bfjl 4 11951 1601 = true := by decide +kernel
theorem part_bfjm : scan (.fork initial deck) 14 f_bfjm 4 12951 1602 = true := by decide +kernel
theorem part_bfjn : scan (.fork initial deck) 14 f_bfjn 4 13951 1603 = true := by decide +kernel
theorem part_bfjo : scan (.fork initial deck) 14 f_bfjo 4 14951 1604 = true := by decide +kernel
theorem part_bfjp : scan (.fork initial deck) 14 f_bfjp 4 15951 1605 = true := by decide +kernel
theorem part_bfj : scan (.fork initial deck) 15 f_bfj 3 951 159 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfjf
  · apply takeCell
    · decide +kernel
    · exact part_bfjg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfji
  · apply takeCell
    · decide +kernel
    · exact part_bfjj
  · apply takeCell
    · decide +kernel
    · exact part_bfjk
  · apply takeCell
    · decide +kernel
    · exact part_bfjl
  · apply takeCell
    · decide +kernel
    · exact part_bfjm
  · apply takeCell
    · decide +kernel
    · exact part_bfjn
  · apply takeCell
    · decide +kernel
    · exact part_bfjo
  · apply takeCell
    · decide +kernel
    · exact part_bfjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfkg : scan (.fork initial deck) 14 f_bfkg 4 7051 1606 = true := by decide +kernel
theorem part_bfkh : scan (.fork initial deck) 14 f_bfkh 4 8051 1607 = true := by decide +kernel
theorem part_bfki : scan (.fork initial deck) 14 f_bfki 4 9051 1608 = true := by decide +kernel
theorem part_bfkj : scan (.fork initial deck) 14 f_bfkj 4 10051 1609 = true := by decide +kernel
theorem part_bfkk : scan (.fork initial deck) 14 f_bfkk 4 11051 1610 = true := by decide +kernel
theorem part_bfkl : scan (.fork initial deck) 14 f_bfkl 4 12051 1611 = true := by decide +kernel
theorem part_bfkm : scan (.fork initial deck) 14 f_bfkm 4 13051 1612 = true := by decide +kernel
theorem part_bfkn : scan (.fork initial deck) 14 f_bfkn 4 14051 1613 = true := by decide +kernel
theorem part_bfko : scan (.fork initial deck) 14 f_bfko 4 15051 1614 = true := by decide +kernel
theorem part_bfkp : scan (.fork initial deck) 14 f_bfkp 4 16051 1615 = true := by decide +kernel
theorem part_bfkq : scan (.fork initial deck) 14 f_bfkq 4 17051 1616 = true := by decide +kernel
theorem part_bfk : scan (.fork initial deck) 15 f_bfk 3 1051 160 = true := by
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
    · exact part_bfkg
  · apply takeCell
    · decide +kernel
    · exact part_bfkh
  · apply takeCell
    · decide +kernel
    · exact part_bfki
  · apply takeCell
    · decide +kernel
    · exact part_bfkj
  · apply takeCell
    · decide +kernel
    · exact part_bfkk
  · apply takeCell
    · decide +kernel
    · exact part_bfkl
  · apply takeCell
    · decide +kernel
    · exact part_bfkm
  · apply takeCell
    · decide +kernel
    · exact part_bfkn
  · apply takeCell
    · decide +kernel
    · exact part_bfko
  · apply takeCell
    · decide +kernel
    · exact part_bfkp
  · apply takeCell
    · decide +kernel
    · exact part_bfkq
  · decide +kernel
  · decide +kernel

theorem part_bflg : scan (.fork initial deck) 14 f_bflg 4 7151 1616 = true := by decide +kernel
theorem part_bflh : scan (.fork initial deck) 14 f_bflh 4 8151 1617 = true := by decide +kernel
theorem part_bfli : scan (.fork initial deck) 14 f_bfli 4 9151 1618 = true := by decide +kernel
theorem part_bflj : scan (.fork initial deck) 14 f_bflj 4 10151 1619 = true := by decide +kernel
theorem part_bflk : scan (.fork initial deck) 14 f_bflk 4 11151 1620 = true := by decide +kernel
theorem part_bfll : scan (.fork initial deck) 14 f_bfll 4 12151 1621 = true := by decide +kernel
theorem part_bflmh : scan (.fork initial deck) 13 f_bflmh 5 83151 16227 = true := by decide +kernel
theorem part_bflmj : scan (.fork initial deck) 13 f_bflmj 5 103151 16229 = true := by decide +kernel
theorem part_bflmk : scan (.fork initial deck) 13 f_bflmk 5 113151 16230 = true := by decide +kernel
theorem part_bflml : scan (.fork initial deck) 13 f_bflml 5 123151 16231 = true := by decide +kernel
theorem part_bflmm : scan (.fork initial deck) 13 f_bflmm 5 133151 16232 = true := by decide +kernel
theorem part_bflm : scan (.fork initial deck) 14 f_bflm 4 13151 1622 = true := by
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
    · exact part_bflmh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bflmj
  · apply takeCell
    · decide +kernel
    · exact part_bflmk
  · apply takeCell
    · decide +kernel
    · exact part_bflml
  · apply takeCell
    · decide +kernel
    · exact part_bflmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfln : scan (.fork initial deck) 14 f_bfln 4 14151 1623 = true := by decide +kernel
theorem part_bflo : scan (.fork initial deck) 14 f_bflo 4 15151 1624 = true := by decide +kernel
theorem part_bflp : scan (.fork initial deck) 14 f_bflp 4 16151 1625 = true := by decide +kernel
theorem part_bflq : scan (.fork initial deck) 14 f_bflq 4 17151 1626 = true := by decide +kernel
theorem part_bflr : scan (.fork initial deck) 14 f_bflr 4 18151 1627 = true := by decide +kernel
theorem part_bfl : scan (.fork initial deck) 15 f_bfl 3 1151 161 = true := by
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
    · exact part_bflg
  · apply takeCell
    · decide +kernel
    · exact part_bflh
  · apply takeCell
    · decide +kernel
    · exact part_bfli
  · apply takeCell
    · decide +kernel
    · exact part_bflj
  · apply takeCell
    · decide +kernel
    · exact part_bflk
  · apply takeCell
    · decide +kernel
    · exact part_bfll
  · apply takeCell
    · decide +kernel
    · exact part_bflm
  · apply takeCell
    · decide +kernel
    · exact part_bfln
  · apply takeCell
    · decide +kernel
    · exact part_bflo
  · apply takeCell
    · decide +kernel
    · exact part_bflp
  · apply takeCell
    · decide +kernel
    · exact part_bflq
  · apply takeCell
    · decide +kernel
    · exact part_bflr
  · decide +kernel

theorem part_bfmh : scan (.fork initial deck) 14 f_bfmh 4 8251 1627 = true := by decide +kernel
theorem part_bfmi : scan (.fork initial deck) 14 f_bfmi 4 9251 1628 = true := by decide +kernel
theorem part_bfmje : scan (.fork initial deck) 13 f_bfmje 5 50251 16294 = true := by decide +kernel
theorem part_bfmjf : scan (.fork initial deck) 13 f_bfmjf 5 60251 16295 = true := by decide +kernel
theorem part_bfmjh : scan (.fork initial deck) 13 f_bfmjh 5 80251 16297 = true := by decide +kernel
theorem part_bfmji : scan (.fork initial deck) 13 f_bfmji 5 90251 16298 = true := by decide +kernel
theorem part_bfmjj : scan (.fork initial deck) 13 f_bfmjj 5 100251 16299 = true := by decide +kernel
theorem part_bfmj : scan (.fork initial deck) 14 f_bfmj 4 10251 1629 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfmje
  · apply takeCell
    · decide +kernel
    · exact part_bfmjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfmjh
  · apply takeCell
    · decide +kernel
    · exact part_bfmji
  · apply takeCell
    · decide +kernel
    · exact part_bfmjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bfmk : scan (.fork initial deck) 14 f_bfmk 4 11251 1630 = true := by decide +kernel
theorem part_bfml : scan (.fork initial deck) 14 f_bfml 4 12251 1631 = true := by decide +kernel
theorem part_bfmm : scan (.fork initial deck) 14 f_bfmm 4 13251 1632 = true := by decide +kernel
theorem part_bfmn : scan (.fork initial deck) 14 f_bfmn 4 14251 1633 = true := by decide +kernel
theorem part_bfmo : scan (.fork initial deck) 14 f_bfmo 4 15251 1634 = true := by decide +kernel
theorem part_bfmp : scan (.fork initial deck) 14 f_bfmp 4 16251 1635 = true := by decide +kernel
theorem part_bfmq : scan (.fork initial deck) 14 f_bfmq 4 17251 1636 = true := by decide +kernel
theorem part_bfms : scan (.fork initial deck) 14 f_bfms 4 19251 1638 = true := by decide +kernel
theorem part_bfm : scan (.fork initial deck) 15 f_bfm 3 1251 162 = true := by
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
    · exact part_bfmh
  · apply takeCell
    · decide +kernel
    · exact part_bfmi
  · apply takeCell
    · decide +kernel
    · exact part_bfmj
  · apply takeCell
    · decide +kernel
    · exact part_bfmk
  · apply takeCell
    · decide +kernel
    · exact part_bfml
  · apply takeCell
    · decide +kernel
    · exact part_bfmm
  · apply takeCell
    · decide +kernel
    · exact part_bfmn
  · apply takeCell
    · decide +kernel
    · exact part_bfmo
  · apply takeCell
    · decide +kernel
    · exact part_bfmp
  · apply takeCell
    · decide +kernel
    · exact part_bfmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfms

theorem part_bfnm : scan (.fork initial deck) 14 f_bfnm 4 13351 1642 = true := by decide +kernel
theorem part_bfnn : scan (.fork initial deck) 14 f_bfnn 4 14351 1643 = true := by decide +kernel
theorem part_bfno : scan (.fork initial deck) 14 f_bfno 4 15351 1644 = true := by decide +kernel
theorem part_bfnp : scan (.fork initial deck) 14 f_bfnp 4 16351 1645 = true := by decide +kernel
theorem part_bfnq : scan (.fork initial deck) 14 f_bfnq 4 17351 1646 = true := by decide +kernel
theorem part_bfnr : scan (.fork initial deck) 14 f_bfnr 4 18351 1647 = true := by decide +kernel
theorem part_bfns : scan (.fork initial deck) 14 f_bfns 4 19351 1648 = true := by decide +kernel
theorem part_bfn : scan (.fork initial deck) 15 f_bfn 3 1351 163 = true := by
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
    · exact part_bfnm
  · apply takeCell
    · decide +kernel
    · exact part_bfnn
  · apply takeCell
    · decide +kernel
    · exact part_bfno
  · apply takeCell
    · decide +kernel
    · exact part_bfnp
  · apply takeCell
    · decide +kernel
    · exact part_bfnq
  · apply takeCell
    · decide +kernel
    · exact part_bfnr
  · apply takeCell
    · decide +kernel
    · exact part_bfns

theorem part_bfo : scan (.fork initial deck) 15 f_bfo 3 1451 164 = true := by decide +kernel
theorem part_bf : scan (.fork initial deck) 16 f_bf 2 51 15 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bfa
  · apply takeCell
    · decide +kernel
    · exact part_bfb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bfd
  · apply takeCell
    · decide +kernel
    · exact part_bfe
  · apply takeCell
    · decide +kernel
    · exact part_bff
  · apply takeCell
    · decide +kernel
    · exact part_bfg
  · apply takeCell
    · decide +kernel
    · exact part_bfh
  · apply takeCell
    · decide +kernel
    · exact part_bfi
  · apply takeCell
    · decide +kernel
    · exact part_bfj
  · apply takeCell
    · decide +kernel
    · exact part_bfk
  · apply takeCell
    · decide +kernel
    · exact part_bfl
  · apply takeCell
    · decide +kernel
    · exact part_bfm
  · apply takeCell
    · decide +kernel
    · exact part_bfn
  · apply takeCell
    · decide +kernel
    · exact part_bfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bga : scan (.fork initial deck) 15 f_bga 3 61 160 = true := by decide +kernel
theorem part_bgb : scan (.fork initial deck) 15 f_bgb 3 161 161 = true := by decide +kernel
theorem part_bgc : scan (.fork initial deck) 15 f_bgc 3 261 162 = true := by decide +kernel
theorem part_bgd : scan (.fork initial deck) 15 f_bgd 3 361 163 = true := by decide +kernel
theorem part_bgee : scan (.fork initial deck) 14 f_bgee 4 4461 1644 = true := by decide +kernel
theorem part_bgej : scan (.fork initial deck) 14 f_bgej 4 9461 1649 = true := by decide +kernel
theorem part_bgen : scan (.fork initial deck) 14 f_bgen 4 13461 1653 = true := by decide +kernel
theorem part_bge : scan (.fork initial deck) 15 f_bge 3 461 164 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgen
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgfa : scan (.fork initial deck) 14 f_bgfa 4 561 1650 = true := by decide +kernel
theorem part_bgfb : scan (.fork initial deck) 14 f_bgfb 4 1561 1651 = true := by decide +kernel
theorem part_bgfc : scan (.fork initial deck) 14 f_bgfc 4 2561 1652 = true := by decide +kernel
theorem part_bgfd : scan (.fork initial deck) 14 f_bgfd 4 3561 1653 = true := by decide +kernel
theorem part_bgfg : scan (.fork initial deck) 14 f_bgfg 4 6561 1656 = true := by decide +kernel
theorem part_bgfh : scan (.fork initial deck) 14 f_bgfh 4 7561 1657 = true := by decide +kernel
theorem part_bgfj : scan (.fork initial deck) 14 f_bgfj 4 9561 1659 = true := by decide +kernel
theorem part_bgfk : scan (.fork initial deck) 14 f_bgfk 4 10561 1660 = true := by decide +kernel
theorem part_bgf : scan (.fork initial deck) 15 f_bgf 3 561 165 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bgfa
  · apply takeCell
    · decide +kernel
    · exact part_bgfb
  · apply takeCell
    · decide +kernel
    · exact part_bgfc
  · apply takeCell
    · decide +kernel
    · exact part_bgfd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgfg
  · apply takeCell
    · decide +kernel
    · exact part_bgfh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgfj
  · apply takeCell
    · decide +kernel
    · exact part_bgfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgga : scan (.fork initial deck) 14 f_bgga 4 661 1660 = true := by decide +kernel
theorem part_bggb : scan (.fork initial deck) 14 f_bggb 4 1661 1661 = true := by decide +kernel
theorem part_bggc : scan (.fork initial deck) 14 f_bggc 4 2661 1662 = true := by decide +kernel
theorem part_bgge : scan (.fork initial deck) 14 f_bgge 4 4661 1664 = true := by decide +kernel
theorem part_bggf : scan (.fork initial deck) 14 f_bggf 4 5661 1665 = true := by decide +kernel
theorem part_bggg : scan (.fork initial deck) 14 f_bggg 4 6661 1666 = true := by decide +kernel
theorem part_bggh : scan (.fork initial deck) 14 f_bggh 4 7661 1667 = true := by decide +kernel
theorem part_bggi : scan (.fork initial deck) 14 f_bggi 4 8661 1668 = true := by decide +kernel
theorem part_bggj : scan (.fork initial deck) 14 f_bggj 4 9661 1669 = true := by decide +kernel
theorem part_bgg : scan (.fork initial deck) 15 f_bgg 3 661 166 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bgga
  · apply takeCell
    · decide +kernel
    · exact part_bggb
  · apply takeCell
    · decide +kernel
    · exact part_bggc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgge
  · apply takeCell
    · decide +kernel
    · exact part_bggf
  · apply takeCell
    · decide +kernel
    · exact part_bggg
  · apply takeCell
    · decide +kernel
    · exact part_bggh
  · apply takeCell
    · decide +kernel
    · exact part_bggi
  · apply takeCell
    · decide +kernel
    · exact part_bggj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bghb : scan (.fork initial deck) 14 f_bghb 4 1761 1671 = true := by decide +kernel
theorem part_bghc : scan (.fork initial deck) 14 f_bghc 4 2761 1672 = true := by decide +kernel
theorem part_bghd : scan (.fork initial deck) 14 f_bghd 4 3761 1673 = true := by decide +kernel
theorem part_bghe : scan (.fork initial deck) 14 f_bghe 4 4761 1674 = true := by decide +kernel
theorem part_bghf : scan (.fork initial deck) 14 f_bghf 4 5761 1675 = true := by decide +kernel
theorem part_bghg : scan (.fork initial deck) 14 f_bghg 4 6761 1676 = true := by decide +kernel
theorem part_bghh : scan (.fork initial deck) 14 f_bghh 4 7761 1677 = true := by decide +kernel
theorem part_bghi : scan (.fork initial deck) 14 f_bghi 4 8761 1678 = true := by decide +kernel
theorem part_bghj : scan (.fork initial deck) 14 f_bghj 4 9761 1679 = true := by decide +kernel
theorem part_bghk : scan (.fork initial deck) 14 f_bghk 4 10761 1680 = true := by decide +kernel
theorem part_bghl : scan (.fork initial deck) 14 f_bghl 4 11761 1681 = true := by decide +kernel
theorem part_bghm : scan (.fork initial deck) 14 f_bghm 4 12761 1682 = true := by decide +kernel
theorem part_bgh : scan (.fork initial deck) 15 f_bgh 3 761 167 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bghb
  · apply takeCell
    · decide +kernel
    · exact part_bghc
  · apply takeCell
    · decide +kernel
    · exact part_bghd
  · apply takeCell
    · decide +kernel
    · exact part_bghe
  · apply takeCell
    · decide +kernel
    · exact part_bghf
  · apply takeCell
    · decide +kernel
    · exact part_bghg
  · apply takeCell
    · decide +kernel
    · exact part_bghh
  · apply takeCell
    · decide +kernel
    · exact part_bghi
  · apply takeCell
    · decide +kernel
    · exact part_bghj
  · apply takeCell
    · decide +kernel
    · exact part_bghk
  · apply takeCell
    · decide +kernel
    · exact part_bghl
  · apply takeCell
    · decide +kernel
    · exact part_bghm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgid : scan (.fork initial deck) 14 f_bgid 4 3861 1683 = true := by decide +kernel
theorem part_bgiec : scan (.fork initial deck) 13 f_bgiec 5 24861 16842 = true := by decide +kernel
theorem part_bgied : scan (.fork initial deck) 13 f_bgied 5 34861 16843 = true := by decide +kernel
theorem part_bgiee : scan (.fork initial deck) 13 f_bgiee 5 44861 16844 = true := by decide +kernel
theorem part_bgieh : scan (.fork initial deck) 13 f_bgieh 5 74861 16847 = true := by decide +kernel
theorem part_bgiej : scan (.fork initial deck) 13 f_bgiej 5 94861 16849 = true := by decide +kernel
theorem part_bgie : scan (.fork initial deck) 14 f_bgie 4 4861 1684 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgiec
  · apply takeCell
    · decide +kernel
    · exact part_bgied
  · apply takeCell
    · decide +kernel
    · exact part_bgiee
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgieh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgiej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgif : scan (.fork initial deck) 14 f_bgif 4 5861 1685 = true := by decide +kernel
theorem part_bgig : scan (.fork initial deck) 14 f_bgig 4 6861 1686 = true := by decide +kernel
theorem part_bgih : scan (.fork initial deck) 14 f_bgih 4 7861 1687 = true := by decide +kernel
theorem part_bgiig : scan (.fork initial deck) 13 f_bgiig 5 68861 16886 = true := by decide +kernel
theorem part_bgiih : scan (.fork initial deck) 13 f_bgiih 5 78861 16887 = true := by decide +kernel
theorem part_bgiii : scan (.fork initial deck) 13 f_bgiii 5 88861 16888 = true := by decide +kernel
theorem part_bgii : scan (.fork initial deck) 14 f_bgii 4 8861 1688 = true := by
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
    · exact part_bgiig
  · apply takeCell
    · decide +kernel
    · exact part_bgiih
  · apply takeCell
    · decide +kernel
    · exact part_bgiii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgij : scan (.fork initial deck) 14 f_bgij 4 9861 1689 = true := by decide +kernel
theorem part_bgikk : scan (.fork initial deck) 13 f_bgikk 5 110861 16910 = true := by decide +kernel
theorem part_bgikl : scan (.fork initial deck) 13 f_bgikl 5 120861 16911 = true := by decide +kernel
theorem part_bgikn : scan (.fork initial deck) 13 f_bgikn 5 140861 16913 = true := by decide +kernel
theorem part_bgiko : scan (.fork initial deck) 13 f_bgiko 5 150861 16914 = true := by decide +kernel
theorem part_bgikp : scan (.fork initial deck) 13 f_bgikp 5 160861 16915 = true := by decide +kernel
theorem part_bgik : scan (.fork initial deck) 14 f_bgik 4 10861 1690 = true := by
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
    · exact part_bgikk
  · apply takeCell
    · decide +kernel
    · exact part_bgikl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgikn
  · apply takeCell
    · decide +kernel
    · exact part_bgiko
  · apply takeCell
    · decide +kernel
    · exact part_bgikp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgil : scan (.fork initial deck) 14 f_bgil 4 11861 1691 = true := by decide +kernel
theorem part_bgim : scan (.fork initial deck) 14 f_bgim 4 12861 1692 = true := by decide +kernel
theorem part_bgin : scan (.fork initial deck) 14 f_bgin 4 13861 1693 = true := by decide +kernel
theorem part_bgi : scan (.fork initial deck) 15 f_bgi 3 861 168 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgid
  · apply takeCell
    · decide +kernel
    · exact part_bgie
  · apply takeCell
    · decide +kernel
    · exact part_bgif
  · apply takeCell
    · decide +kernel
    · exact part_bgig
  · apply takeCell
    · decide +kernel
    · exact part_bgih
  · apply takeCell
    · decide +kernel
    · exact part_bgii
  · apply takeCell
    · decide +kernel
    · exact part_bgij
  · apply takeCell
    · decide +kernel
    · exact part_bgik
  · apply takeCell
    · decide +kernel
    · exact part_bgil
  · apply takeCell
    · decide +kernel
    · exact part_bgim
  · apply takeCell
    · decide +kernel
    · exact part_bgin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgjd : scan (.fork initial deck) 14 f_bgjd 4 3961 1693 = true := by decide +kernel
theorem part_bgje : scan (.fork initial deck) 14 f_bgje 4 4961 1694 = true := by decide +kernel
theorem part_bgjf : scan (.fork initial deck) 14 f_bgjf 4 5961 1695 = true := by decide +kernel
theorem part_bgjg : scan (.fork initial deck) 14 f_bgjg 4 6961 1696 = true := by decide +kernel
theorem part_bgjh : scan (.fork initial deck) 14 f_bgjh 4 7961 1697 = true := by decide +kernel
theorem part_bgji : scan (.fork initial deck) 14 f_bgji 4 8961 1698 = true := by decide +kernel
theorem part_bgjjg : scan (.fork initial deck) 13 f_bgjjg 5 69961 16996 = true := by decide +kernel
theorem part_bgjjh : scan (.fork initial deck) 13 f_bgjjh 5 79961 16997 = true := by decide +kernel
theorem part_bgjjj : scan (.fork initial deck) 13 f_bgjjj 5 99961 16999 = true := by decide +kernel
theorem part_bgjjk : scan (.fork initial deck) 13 f_bgjjk 5 109961 17000 = true := by decide +kernel
theorem part_bgjjo : scan (.fork initial deck) 13 f_bgjjo 5 149961 17004 = true := by decide +kernel
theorem part_bgjj : scan (.fork initial deck) 14 f_bgjj 4 9961 1699 = true := by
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
    · exact part_bgjjg
  · apply takeCell
    · decide +kernel
    · exact part_bgjjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgjjj
  · apply takeCell
    · decide +kernel
    · exact part_bgjjk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgjjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgjk : scan (.fork initial deck) 14 f_bgjk 4 10961 1700 = true := by decide +kernel
theorem part_bgjl : scan (.fork initial deck) 14 f_bgjl 4 11961 1701 = true := by decide +kernel
theorem part_bgjm : scan (.fork initial deck) 14 f_bgjm 4 12961 1702 = true := by decide +kernel
theorem part_bgjn : scan (.fork initial deck) 14 f_bgjn 4 13961 1703 = true := by decide +kernel
theorem part_bgjo : scan (.fork initial deck) 14 f_bgjo 4 14961 1704 = true := by decide +kernel
theorem part_bgj : scan (.fork initial deck) 15 f_bgj 3 961 169 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgjd
  · apply takeCell
    · decide +kernel
    · exact part_bgje
  · apply takeCell
    · decide +kernel
    · exact part_bgjf
  · apply takeCell
    · decide +kernel
    · exact part_bgjg
  · apply takeCell
    · decide +kernel
    · exact part_bgjh
  · apply takeCell
    · decide +kernel
    · exact part_bgji
  · apply takeCell
    · decide +kernel
    · exact part_bgjj
  · apply takeCell
    · decide +kernel
    · exact part_bgjk
  · apply takeCell
    · decide +kernel
    · exact part_bgjl
  · apply takeCell
    · decide +kernel
    · exact part_bgjm
  · apply takeCell
    · decide +kernel
    · exact part_bgjn
  · apply takeCell
    · decide +kernel
    · exact part_bgjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgke : scan (.fork initial deck) 14 f_bgke 4 5061 1704 = true := by decide +kernel
theorem part_bgkf : scan (.fork initial deck) 14 f_bgkf 4 6061 1705 = true := by decide +kernel
theorem part_bgkg : scan (.fork initial deck) 14 f_bgkg 4 7061 1706 = true := by decide +kernel
theorem part_bgki : scan (.fork initial deck) 14 f_bgki 4 9061 1708 = true := by decide +kernel
theorem part_bgkj : scan (.fork initial deck) 14 f_bgkj 4 10061 1709 = true := by decide +kernel
theorem part_bgkk : scan (.fork initial deck) 14 f_bgkk 4 11061 1710 = true := by decide +kernel
theorem part_bgkl : scan (.fork initial deck) 14 f_bgkl 4 12061 1711 = true := by decide +kernel
theorem part_bgkm : scan (.fork initial deck) 14 f_bgkm 4 13061 1712 = true := by decide +kernel
theorem part_bgkn : scan (.fork initial deck) 14 f_bgkn 4 14061 1713 = true := by decide +kernel
theorem part_bgko : scan (.fork initial deck) 14 f_bgko 4 15061 1714 = true := by decide +kernel
theorem part_bgk : scan (.fork initial deck) 15 f_bgk 3 1061 170 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgke
  · apply takeCell
    · decide +kernel
    · exact part_bgkf
  · apply takeCell
    · decide +kernel
    · exact part_bgkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgki
  · apply takeCell
    · decide +kernel
    · exact part_bgkj
  · apply takeCell
    · decide +kernel
    · exact part_bgkk
  · apply takeCell
    · decide +kernel
    · exact part_bgkl
  · apply takeCell
    · decide +kernel
    · exact part_bgkm
  · apply takeCell
    · decide +kernel
    · exact part_bgkn
  · apply takeCell
    · decide +kernel
    · exact part_bgko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bglf : scan (.fork initial deck) 14 f_bglf 4 6161 1715 = true := by decide +kernel
theorem part_bglg : scan (.fork initial deck) 14 f_bglg 4 7161 1716 = true := by decide +kernel
theorem part_bglh : scan (.fork initial deck) 14 f_bglh 4 8161 1717 = true := by decide +kernel
theorem part_bgli : scan (.fork initial deck) 14 f_bgli 4 9161 1718 = true := by decide +kernel
theorem part_bglj : scan (.fork initial deck) 14 f_bglj 4 10161 1719 = true := by decide +kernel
theorem part_bglk : scan (.fork initial deck) 14 f_bglk 4 11161 1720 = true := by decide +kernel
theorem part_bglm : scan (.fork initial deck) 14 f_bglm 4 13161 1722 = true := by decide +kernel
theorem part_bgln : scan (.fork initial deck) 14 f_bgln 4 14161 1723 = true := by decide +kernel
theorem part_bglo : scan (.fork initial deck) 14 f_bglo 4 15161 1724 = true := by decide +kernel
theorem part_bglq : scan (.fork initial deck) 14 f_bglq 4 17161 1726 = true := by decide +kernel
theorem part_bgl : scan (.fork initial deck) 15 f_bgl 3 1161 171 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bglf
  · apply takeCell
    · decide +kernel
    · exact part_bglg
  · apply takeCell
    · decide +kernel
    · exact part_bglh
  · apply takeCell
    · decide +kernel
    · exact part_bgli
  · apply takeCell
    · decide +kernel
    · exact part_bglj
  · apply takeCell
    · decide +kernel
    · exact part_bglk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bglm
  · apply takeCell
    · decide +kernel
    · exact part_bgln
  · apply takeCell
    · decide +kernel
    · exact part_bglo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bglq
  · decide +kernel
  · decide +kernel

theorem part_bgmh : scan (.fork initial deck) 14 f_bgmh 4 8261 1727 = true := by decide +kernel
theorem part_bgmi : scan (.fork initial deck) 14 f_bgmi 4 9261 1728 = true := by decide +kernel
theorem part_bgmj : scan (.fork initial deck) 14 f_bgmj 4 10261 1729 = true := by decide +kernel
theorem part_bgmk : scan (.fork initial deck) 14 f_bgmk 4 11261 1730 = true := by decide +kernel
theorem part_bgml : scan (.fork initial deck) 14 f_bgml 4 12261 1731 = true := by decide +kernel
theorem part_bgmm : scan (.fork initial deck) 14 f_bgmm 4 13261 1732 = true := by decide +kernel
theorem part_bgmn : scan (.fork initial deck) 14 f_bgmn 4 14261 1733 = true := by decide +kernel
theorem part_bgmo : scan (.fork initial deck) 14 f_bgmo 4 15261 1734 = true := by decide +kernel
theorem part_bgmp : scan (.fork initial deck) 14 f_bgmp 4 16261 1735 = true := by decide +kernel
theorem part_bgmq : scan (.fork initial deck) 14 f_bgmq 4 17261 1736 = true := by decide +kernel
theorem part_bgm : scan (.fork initial deck) 15 f_bgm 3 1261 172 = true := by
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
    · exact part_bgmh
  · apply takeCell
    · decide +kernel
    · exact part_bgmi
  · apply takeCell
    · decide +kernel
    · exact part_bgmj
  · apply takeCell
    · decide +kernel
    · exact part_bgmk
  · apply takeCell
    · decide +kernel
    · exact part_bgml
  · apply takeCell
    · decide +kernel
    · exact part_bgmm
  · apply takeCell
    · decide +kernel
    · exact part_bgmn
  · apply takeCell
    · decide +kernel
    · exact part_bgmo
  · apply takeCell
    · decide +kernel
    · exact part_bgmp
  · apply takeCell
    · decide +kernel
    · exact part_bgmq
  · decide +kernel
  · decide +kernel

theorem part_bgnj : scan (.fork initial deck) 14 f_bgnj 4 10361 1739 = true := by decide +kernel
theorem part_bgnkc : scan (.fork initial deck) 13 f_bgnkc 5 31361 17402 = true := by decide +kernel
theorem part_bgnkf : scan (.fork initial deck) 13 f_bgnkf 5 61361 17405 = true := by decide +kernel
theorem part_bgnkg : scan (.fork initial deck) 13 f_bgnkg 5 71361 17406 = true := by decide +kernel
theorem part_bgnkj : scan (.fork initial deck) 13 f_bgnkj 5 101361 17409 = true := by decide +kernel
theorem part_bgnkk : scan (.fork initial deck) 13 f_bgnkk 5 111361 17410 = true := by decide +kernel
theorem part_bgnk : scan (.fork initial deck) 14 f_bgnk 4 11361 1740 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgnkc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgnkf
  · apply takeCell
    · decide +kernel
    · exact part_bgnkg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgnkj
  · apply takeCell
    · decide +kernel
    · exact part_bgnkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgnl : scan (.fork initial deck) 14 f_bgnl 4 12361 1741 = true := by decide +kernel
theorem part_bgnm : scan (.fork initial deck) 14 f_bgnm 4 13361 1742 = true := by decide +kernel
theorem part_bgnne : scan (.fork initial deck) 13 f_bgnne 5 54361 17434 = true := by decide +kernel
theorem part_bgnng : scan (.fork initial deck) 13 f_bgnng 5 74361 17436 = true := by decide +kernel
theorem part_bgnnh : scan (.fork initial deck) 13 f_bgnnh 5 84361 17437 = true := by decide +kernel
theorem part_bgnni : scan (.fork initial deck) 13 f_bgnni 5 94361 17438 = true := by decide +kernel
theorem part_bgnn : scan (.fork initial deck) 14 f_bgnn 4 14361 1743 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgnne
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgnng
  · apply takeCell
    · decide +kernel
    · exact part_bgnnh
  · apply takeCell
    · decide +kernel
    · exact part_bgnni
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bgno : scan (.fork initial deck) 14 f_bgno 4 15361 1744 = true := by decide +kernel
theorem part_bgnp : scan (.fork initial deck) 14 f_bgnp 4 16361 1745 = true := by decide +kernel
theorem part_bgnq : scan (.fork initial deck) 14 f_bgnq 4 17361 1746 = true := by decide +kernel
theorem part_bgnr : scan (.fork initial deck) 14 f_bgnr 4 18361 1747 = true := by decide +kernel
theorem part_bgn : scan (.fork initial deck) 15 f_bgn 3 1361 173 = true := by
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
    · exact part_bgnj
  · apply takeCell
    · decide +kernel
    · exact part_bgnk
  · apply takeCell
    · decide +kernel
    · exact part_bgnl
  · apply takeCell
    · decide +kernel
    · exact part_bgnm
  · apply takeCell
    · decide +kernel
    · exact part_bgnn
  · apply takeCell
    · decide +kernel
    · exact part_bgno
  · apply takeCell
    · decide +kernel
    · exact part_bgnp
  · apply takeCell
    · decide +kernel
    · exact part_bgnq
  · apply takeCell
    · decide +kernel
    · exact part_bgnr
  · decide +kernel

theorem part_bgom : scan (.fork initial deck) 14 f_bgom 4 13461 1752 = true := by decide +kernel
theorem part_bgon : scan (.fork initial deck) 14 f_bgon 4 14461 1753 = true := by decide +kernel
theorem part_bgoo : scan (.fork initial deck) 14 f_bgoo 4 15461 1754 = true := by decide +kernel
theorem part_bgop : scan (.fork initial deck) 14 f_bgop 4 16461 1755 = true := by decide +kernel
theorem part_bgoq : scan (.fork initial deck) 14 f_bgoq 4 17461 1756 = true := by decide +kernel
theorem part_bgor : scan (.fork initial deck) 14 f_bgor 4 18461 1757 = true := by decide +kernel
theorem part_bgos : scan (.fork initial deck) 14 f_bgos 4 19461 1758 = true := by decide +kernel
theorem part_bgo : scan (.fork initial deck) 15 f_bgo 3 1461 174 = true := by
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
    · exact part_bgom
  · apply takeCell
    · decide +kernel
    · exact part_bgon
  · apply takeCell
    · decide +kernel
    · exact part_bgoo
  · apply takeCell
    · decide +kernel
    · exact part_bgop
  · apply takeCell
    · decide +kernel
    · exact part_bgoq
  · apply takeCell
    · decide +kernel
    · exact part_bgor
  · apply takeCell
    · decide +kernel
    · exact part_bgos

theorem part_bgpa : scan (.fork initial deck) 14 f_bgpa 4 1561 1750 = true := by decide +kernel
theorem part_bgpb : scan (.fork initial deck) 14 f_bgpb 4 2561 1751 = true := by decide +kernel
theorem part_bgpg : scan (.fork initial deck) 14 f_bgpg 4 7561 1756 = true := by decide +kernel
theorem part_bgph : scan (.fork initial deck) 14 f_bgph 4 8561 1757 = true := by decide +kernel
theorem part_bgpj : scan (.fork initial deck) 14 f_bgpj 4 10561 1759 = true := by decide +kernel
theorem part_bgp : scan (.fork initial deck) 15 f_bgp 3 1561 175 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bgpa
  · apply takeCell
    · decide +kernel
    · exact part_bgpb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgpg
  · apply takeCell
    · decide +kernel
    · exact part_bgph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bgpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bg : scan (.fork initial deck) 16 f_bg 2 61 16 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bga
  · apply takeCell
    · decide +kernel
    · exact part_bgb
  · apply takeCell
    · decide +kernel
    · exact part_bgc
  · apply takeCell
    · decide +kernel
    · exact part_bgd
  · apply takeCell
    · decide +kernel
    · exact part_bge
  · apply takeCell
    · decide +kernel
    · exact part_bgf
  · apply takeCell
    · decide +kernel
    · exact part_bgg
  · apply takeCell
    · decide +kernel
    · exact part_bgh
  · apply takeCell
    · decide +kernel
    · exact part_bgi
  · apply takeCell
    · decide +kernel
    · exact part_bgj
  · apply takeCell
    · decide +kernel
    · exact part_bgk
  · apply takeCell
    · decide +kernel
    · exact part_bgl
  · apply takeCell
    · decide +kernel
    · exact part_bgm
  · apply takeCell
    · decide +kernel
    · exact part_bgn
  · apply takeCell
    · decide +kernel
    · exact part_bgo
  · apply takeCell
    · decide +kernel
    · exact part_bgp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bha : scan (.fork initial deck) 15 f_bha 3 71 170 = true := by decide +kernel
theorem part_bhb : scan (.fork initial deck) 15 f_bhb 3 171 171 = true := by decide +kernel
theorem part_bhfa : scan (.fork initial deck) 14 f_bhfa 4 571 1750 = true := by decide +kernel
theorem part_bhfj : scan (.fork initial deck) 14 f_bhfj 4 9571 1759 = true := by decide +kernel
theorem part_bhfk : scan (.fork initial deck) 14 f_bhfk 4 10571 1760 = true := by decide +kernel
theorem part_bhfl : scan (.fork initial deck) 14 f_bhfl 4 11571 1761 = true := by decide +kernel
theorem part_bhfm : scan (.fork initial deck) 14 f_bhfm 4 12571 1762 = true := by decide +kernel
theorem part_bhfn : scan (.fork initial deck) 14 f_bhfn 4 13571 1763 = true := by decide +kernel
theorem part_bhfp : scan (.fork initial deck) 14 f_bhfp 4 15571 1765 = true := by decide +kernel
theorem part_bhfq : scan (.fork initial deck) 14 f_bhfq 4 16571 1766 = true := by decide +kernel
theorem part_bhfs : scan (.fork initial deck) 14 f_bhfs 4 18571 1768 = true := by decide +kernel
theorem part_bhf : scan (.fork initial deck) 15 f_bhf 3 571 175 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bhfa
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
    · exact part_bhfj
  · apply takeCell
    · decide +kernel
    · exact part_bhfk
  · apply takeCell
    · decide +kernel
    · exact part_bhfl
  · apply takeCell
    · decide +kernel
    · exact part_bhfm
  · apply takeCell
    · decide +kernel
    · exact part_bhfn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhfp
  · apply takeCell
    · decide +kernel
    · exact part_bhfq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhfs

theorem part_bhga : scan (.fork initial deck) 14 f_bhga 4 671 1760 = true := by decide +kernel
theorem part_bhgb : scan (.fork initial deck) 14 f_bhgb 4 1671 1761 = true := by decide +kernel
theorem part_bhgcc : scan (.fork initial deck) 13 f_bhgcc 5 22671 17622 = true := by decide +kernel
theorem part_bhgce : scan (.fork initial deck) 13 f_bhgce 5 42671 17624 = true := by decide +kernel
theorem part_bhgcf : scan (.fork initial deck) 13 f_bhgcf 5 52671 17625 = true := by decide +kernel
theorem part_bhgcg : scan (.fork initial deck) 13 f_bhgcg 5 62671 17626 = true := by decide +kernel
theorem part_bhgch : scan (.fork initial deck) 13 f_bhgch 5 72671 17627 = true := by decide +kernel
theorem part_bhgci : scan (.fork initial deck) 13 f_bhgci 5 82671 17628 = true := by decide +kernel
theorem part_bhgc : scan (.fork initial deck) 14 f_bhgc 4 2671 1762 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhgcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhgce
  · apply takeCell
    · decide +kernel
    · exact part_bhgcf
  · apply takeCell
    · decide +kernel
    · exact part_bhgcg
  · apply takeCell
    · decide +kernel
    · exact part_bhgch
  · apply takeCell
    · decide +kernel
    · exact part_bhgci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bhgd : scan (.fork initial deck) 14 f_bhgd 4 3671 1763 = true := by decide +kernel
theorem part_bhge : scan (.fork initial deck) 14 f_bhge 4 4671 1764 = true := by decide +kernel
theorem part_bhgf : scan (.fork initial deck) 14 f_bhgf 4 5671 1765 = true := by decide +kernel
theorem part_bhgj : scan (.fork initial deck) 14 f_bhgj 4 9671 1769 = true := by decide +kernel
theorem part_bhgk : scan (.fork initial deck) 14 f_bhgk 4 10671 1770 = true := by decide +kernel
theorem part_bhg : scan (.fork initial deck) 15 f_bhg 3 671 176 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bhga
  · apply takeCell
    · decide +kernel
    · exact part_bhgb
  · apply takeCell
    · decide +kernel
    · exact part_bhgc
  · apply takeCell
    · decide +kernel
    · exact part_bhgd
  · apply takeCell
    · decide +kernel
    · exact part_bhge
  · apply takeCell
    · decide +kernel
    · exact part_bhgf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhgj
  · apply takeCell
    · decide +kernel
    · exact part_bhgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bhha : scan (.fork initial deck) 14 f_bhha 4 771 1770 = true := by decide +kernel
theorem part_bhhba : scan (.fork initial deck) 13 f_bhhba 5 1771 17710 = true := by decide +kernel
theorem part_bhhbb : scan (.fork initial deck) 13 f_bhhbb 5 11771 17711 = true := by decide +kernel
theorem part_bhhbc : scan (.fork initial deck) 13 f_bhhbc 5 21771 17712 = true := by decide +kernel
theorem part_bhhbd : scan (.fork initial deck) 13 f_bhhbd 5 31771 17713 = true := by decide +kernel
theorem part_bhhb : scan (.fork initial deck) 14 f_bhhb 4 1771 1771 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bhhba
  · apply takeCell
    · decide +kernel
    · exact part_bhhbb
  · apply takeCell
    · decide +kernel
    · exact part_bhhbc
  · apply takeCell
    · decide +kernel
    · exact part_bhhbd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bhhc : scan (.fork initial deck) 14 f_bhhc 4 2771 1772 = true := by decide +kernel
theorem part_bhhd : scan (.fork initial deck) 14 f_bhhd 4 3771 1773 = true := by decide +kernel
theorem part_bhhe : scan (.fork initial deck) 14 f_bhhe 4 4771 1774 = true := by decide +kernel
theorem part_bhhf : scan (.fork initial deck) 14 f_bhhf 4 5771 1775 = true := by decide +kernel
theorem part_bhhg : scan (.fork initial deck) 14 f_bhhg 4 6771 1776 = true := by decide +kernel
theorem part_bhhh : scan (.fork initial deck) 14 f_bhhh 4 7771 1777 = true := by decide +kernel
theorem part_bhhi : scan (.fork initial deck) 14 f_bhhi 4 8771 1778 = true := by decide +kernel
theorem part_bhhj : scan (.fork initial deck) 14 f_bhhj 4 9771 1779 = true := by decide +kernel
theorem part_bhh : scan (.fork initial deck) 15 f_bhh 3 771 177 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bhha
  · apply takeCell
    · decide +kernel
    · exact part_bhhb
  · apply takeCell
    · decide +kernel
    · exact part_bhhc
  · apply takeCell
    · decide +kernel
    · exact part_bhhd
  · apply takeCell
    · decide +kernel
    · exact part_bhhe
  · apply takeCell
    · decide +kernel
    · exact part_bhhf
  · apply takeCell
    · decide +kernel
    · exact part_bhhg
  · apply takeCell
    · decide +kernel
    · exact part_bhhh
  · apply takeCell
    · decide +kernel
    · exact part_bhhi
  · apply takeCell
    · decide +kernel
    · exact part_bhhj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bhid : scan (.fork initial deck) 14 f_bhid 4 3871 1783 = true := by decide +kernel
theorem part_bhie : scan (.fork initial deck) 14 f_bhie 4 4871 1784 = true := by decide +kernel
theorem part_bhih : scan (.fork initial deck) 14 f_bhih 4 7871 1787 = true := by decide +kernel
theorem part_bhii : scan (.fork initial deck) 14 f_bhii 4 8871 1788 = true := by decide +kernel
theorem part_bhij : scan (.fork initial deck) 14 f_bhij 4 9871 1789 = true := by decide +kernel
theorem part_bhik : scan (.fork initial deck) 14 f_bhik 4 10871 1790 = true := by decide +kernel
theorem part_bhi : scan (.fork initial deck) 15 f_bhi 3 871 178 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhid
  · apply takeCell
    · decide +kernel
    · exact part_bhie
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhih
  · apply takeCell
    · decide +kernel
    · exact part_bhii
  · apply takeCell
    · decide +kernel
    · exact part_bhij
  · apply takeCell
    · decide +kernel
    · exact part_bhik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bhjd : scan (.fork initial deck) 14 f_bhjd 4 3971 1793 = true := by decide +kernel
theorem part_bhje : scan (.fork initial deck) 14 f_bhje 4 4971 1794 = true := by decide +kernel
theorem part_bhjh : scan (.fork initial deck) 14 f_bhjh 4 7971 1797 = true := by decide +kernel
theorem part_bhji : scan (.fork initial deck) 14 f_bhji 4 8971 1798 = true := by decide +kernel
theorem part_bhjj : scan (.fork initial deck) 14 f_bhjj 4 9971 1799 = true := by decide +kernel
theorem part_bhjl : scan (.fork initial deck) 14 f_bhjl 4 11971 1801 = true := by decide +kernel
theorem part_bhj : scan (.fork initial deck) 15 f_bhj 3 971 179 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhjd
  · apply takeCell
    · decide +kernel
    · exact part_bhje
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhjh
  · apply takeCell
    · decide +kernel
    · exact part_bhji
  · apply takeCell
    · decide +kernel
    · exact part_bhjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bhk : scan (.fork initial deck) 15 f_bhk 3 1071 180 = true := by decide +kernel
theorem part_bhl : scan (.fork initial deck) 15 f_bhl 3 1171 181 = true := by decide +kernel
theorem part_bhm : scan (.fork initial deck) 15 f_bhm 3 1271 182 = true := by decide +kernel
theorem part_bhn : scan (.fork initial deck) 15 f_bhn 3 1371 183 = true := by decide +kernel
theorem part_bho : scan (.fork initial deck) 15 f_bho 3 1471 184 = true := by decide +kernel
theorem part_bhp : scan (.fork initial deck) 15 f_bhp 3 1571 185 = true := by decide +kernel
theorem part_bhq : scan (.fork initial deck) 15 f_bhq 3 1671 186 = true := by decide +kernel
theorem part_bh : scan (.fork initial deck) 16 f_bh 2 71 17 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bha
  · apply takeCell
    · decide +kernel
    · exact part_bhb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bhf
  · apply takeCell
    · decide +kernel
    · exact part_bhg
  · apply takeCell
    · decide +kernel
    · exact part_bhh
  · apply takeCell
    · decide +kernel
    · exact part_bhi
  · apply takeCell
    · decide +kernel
    · exact part_bhj
  · apply takeCell
    · decide +kernel
    · exact part_bhk
  · apply takeCell
    · decide +kernel
    · exact part_bhl
  · apply takeCell
    · decide +kernel
    · exact part_bhm
  · apply takeCell
    · decide +kernel
    · exact part_bhn
  · apply takeCell
    · decide +kernel
    · exact part_bho
  · apply takeCell
    · decide +kernel
    · exact part_bhp
  · apply takeCell
    · decide +kernel
    · exact part_bhq
  · decide +kernel
  · decide +kernel

theorem part_bia : scan (.fork initial deck) 15 f_bia 3 81 180 = true := by decide +kernel
theorem part_bib : scan (.fork initial deck) 15 f_bib 3 181 181 = true := by decide +kernel
theorem part_bih : scan (.fork initial deck) 15 f_bih 3 781 187 = true := by decide +kernel
theorem part_biib : scan (.fork initial deck) 14 f_biib 4 1881 1881 = true := by decide +kernel
theorem part_biic : scan (.fork initial deck) 14 f_biic 4 2881 1882 = true := by decide +kernel
theorem part_biid : scan (.fork initial deck) 14 f_biid 4 3881 1883 = true := by decide +kernel
theorem part_biie : scan (.fork initial deck) 14 f_biie 4 4881 1884 = true := by decide +kernel
theorem part_biih : scan (.fork initial deck) 14 f_biih 4 7881 1887 = true := by decide +kernel
theorem part_biii : scan (.fork initial deck) 14 f_biii 4 8881 1888 = true := by decide +kernel
theorem part_biij : scan (.fork initial deck) 14 f_biij 4 9881 1889 = true := by decide +kernel
theorem part_bii : scan (.fork initial deck) 15 f_bii 3 881 188 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_biib
  · apply takeCell
    · decide +kernel
    · exact part_biic
  · apply takeCell
    · decide +kernel
    · exact part_biid
  · apply takeCell
    · decide +kernel
    · exact part_biie
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_biih
  · apply takeCell
    · decide +kernel
    · exact part_biii
  · apply takeCell
    · decide +kernel
    · exact part_biij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bijc : scan (.fork initial deck) 14 f_bijc 4 2981 1892 = true := by decide +kernel
theorem part_bijd : scan (.fork initial deck) 14 f_bijd 4 3981 1893 = true := by decide +kernel
theorem part_bije : scan (.fork initial deck) 14 f_bije 4 4981 1894 = true := by decide +kernel
theorem part_bijf : scan (.fork initial deck) 14 f_bijf 4 5981 1895 = true := by decide +kernel
theorem part_bijg : scan (.fork initial deck) 14 f_bijg 4 6981 1896 = true := by decide +kernel
theorem part_biji : scan (.fork initial deck) 14 f_biji 4 8981 1898 = true := by decide +kernel
theorem part_bijj : scan (.fork initial deck) 14 f_bijj 4 9981 1899 = true := by decide +kernel
theorem part_bij : scan (.fork initial deck) 15 f_bij 3 981 189 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bijc
  · apply takeCell
    · decide +kernel
    · exact part_bijd
  · apply takeCell
    · decide +kernel
    · exact part_bije
  · apply takeCell
    · decide +kernel
    · exact part_bijf
  · apply takeCell
    · decide +kernel
    · exact part_bijg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_biji
  · apply takeCell
    · decide +kernel
    · exact part_bijj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bikc : scan (.fork initial deck) 14 f_bikc 4 3081 1902 = true := by decide +kernel
theorem part_bikd : scan (.fork initial deck) 14 f_bikd 4 4081 1903 = true := by decide +kernel
theorem part_bikf : scan (.fork initial deck) 14 f_bikf 4 6081 1905 = true := by decide +kernel
theorem part_bikg : scan (.fork initial deck) 14 f_bikg 4 7081 1906 = true := by decide +kernel
theorem part_bikh : scan (.fork initial deck) 14 f_bikh 4 8081 1907 = true := by decide +kernel
theorem part_biki : scan (.fork initial deck) 14 f_biki 4 9081 1908 = true := by decide +kernel
theorem part_bikj : scan (.fork initial deck) 14 f_bikj 4 10081 1909 = true := by decide +kernel
theorem part_bikk : scan (.fork initial deck) 14 f_bikk 4 11081 1910 = true := by decide +kernel
theorem part_bikl : scan (.fork initial deck) 14 f_bikl 4 12081 1911 = true := by decide +kernel
theorem part_bik : scan (.fork initial deck) 15 f_bik 3 1081 190 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bikc
  · apply takeCell
    · decide +kernel
    · exact part_bikd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bikf
  · apply takeCell
    · decide +kernel
    · exact part_bikg
  · apply takeCell
    · decide +kernel
    · exact part_bikh
  · apply takeCell
    · decide +kernel
    · exact part_biki
  · apply takeCell
    · decide +kernel
    · exact part_bikj
  · apply takeCell
    · decide +kernel
    · exact part_bikk
  · apply takeCell
    · decide +kernel
    · exact part_bikl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bild : scan (.fork initial deck) 14 f_bild 4 4181 1913 = true := by decide +kernel
theorem part_bile : scan (.fork initial deck) 14 f_bile 4 5181 1914 = true := by decide +kernel
theorem part_bilfa : scan (.fork initial deck) 13 f_bilfa 5 6181 19150 = true := by decide +kernel
theorem part_bilfc : scan (.fork initial deck) 13 f_bilfc 5 26181 19152 = true := by decide +kernel
theorem part_bilfd : scan (.fork initial deck) 13 f_bilfd 5 36181 19153 = true := by decide +kernel
theorem part_bilfe : scan (.fork initial deck) 13 f_bilfe 5 46181 19154 = true := by decide +kernel
theorem part_bilff : scan (.fork initial deck) 13 f_bilff 5 56181 19155 = true := by decide +kernel
theorem part_bilfg : scan (.fork initial deck) 13 f_bilfg 5 66181 19156 = true := by decide +kernel
theorem part_bilfj : scan (.fork initial deck) 13 f_bilfj 5 96181 19159 = true := by decide +kernel
theorem part_bilf : scan (.fork initial deck) 14 f_bilf 4 6181 1915 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bilfa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bilfc
  · apply takeCell
    · decide +kernel
    · exact part_bilfd
  · apply takeCell
    · decide +kernel
    · exact part_bilfe
  · apply takeCell
    · decide +kernel
    · exact part_bilff
  · apply takeCell
    · decide +kernel
    · exact part_bilfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bilfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bilg : scan (.fork initial deck) 14 f_bilg 4 7181 1916 = true := by decide +kernel
theorem part_bilh : scan (.fork initial deck) 14 f_bilh 4 8181 1917 = true := by decide +kernel
theorem part_bili : scan (.fork initial deck) 14 f_bili 4 9181 1918 = true := by decide +kernel
theorem part_bilk : scan (.fork initial deck) 14 f_bilk 4 11181 1920 = true := by decide +kernel
theorem part_bil : scan (.fork initial deck) 15 f_bil 3 1181 191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bild
  · apply takeCell
    · decide +kernel
    · exact part_bile
  · apply takeCell
    · decide +kernel
    · exact part_bilf
  · apply takeCell
    · decide +kernel
    · exact part_bilg
  · apply takeCell
    · decide +kernel
    · exact part_bilh
  · apply takeCell
    · decide +kernel
    · exact part_bili
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bilk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bimk : scan (.fork initial deck) 14 f_bimk 4 11281 1930 = true := by decide +kernel
theorem part_biml : scan (.fork initial deck) 14 f_biml 4 12281 1931 = true := by decide +kernel
theorem part_bimm : scan (.fork initial deck) 14 f_bimm 4 13281 1932 = true := by decide +kernel
theorem part_bimn : scan (.fork initial deck) 14 f_bimn 4 14281 1933 = true := by decide +kernel
theorem part_bim : scan (.fork initial deck) 15 f_bim 3 1281 192 = true := by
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
    · exact part_bimk
  · apply takeCell
    · decide +kernel
    · exact part_biml
  · apply takeCell
    · decide +kernel
    · exact part_bimm
  · apply takeCell
    · decide +kernel
    · exact part_bimn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_binf : scan (.fork initial deck) 14 f_binf 4 6381 1935 = true := by decide +kernel
theorem part_binh : scan (.fork initial deck) 14 f_binh 4 8381 1937 = true := by decide +kernel
theorem part_bini : scan (.fork initial deck) 14 f_bini 4 9381 1938 = true := by decide +kernel
theorem part_binj : scan (.fork initial deck) 14 f_binj 4 10381 1939 = true := by decide +kernel
theorem part_bink : scan (.fork initial deck) 14 f_bink 4 11381 1940 = true := by decide +kernel
theorem part_binl : scan (.fork initial deck) 14 f_binl 4 12381 1941 = true := by decide +kernel
theorem part_binm : scan (.fork initial deck) 14 f_binm 4 13381 1942 = true := by decide +kernel
theorem part_binn : scan (.fork initial deck) 14 f_binn 4 14381 1943 = true := by decide +kernel
theorem part_bino : scan (.fork initial deck) 14 f_bino 4 15381 1944 = true := by decide +kernel
theorem part_binp : scan (.fork initial deck) 14 f_binp 4 16381 1945 = true := by decide +kernel
theorem part_bin : scan (.fork initial deck) 15 f_bin 3 1381 193 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_binf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_binh
  · apply takeCell
    · decide +kernel
    · exact part_bini
  · apply takeCell
    · decide +kernel
    · exact part_binj
  · apply takeCell
    · decide +kernel
    · exact part_bink
  · apply takeCell
    · decide +kernel
    · exact part_binl
  · apply takeCell
    · decide +kernel
    · exact part_binm
  · apply takeCell
    · decide +kernel
    · exact part_binn
  · apply takeCell
    · decide +kernel
    · exact part_bino
  · apply takeCell
    · decide +kernel
    · exact part_binp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bioj : scan (.fork initial deck) 14 f_bioj 4 10481 1949 = true := by decide +kernel
theorem part_biok : scan (.fork initial deck) 14 f_biok 4 11481 1950 = true := by decide +kernel
theorem part_biol : scan (.fork initial deck) 14 f_biol 4 12481 1951 = true := by decide +kernel
theorem part_biom : scan (.fork initial deck) 14 f_biom 4 13481 1952 = true := by decide +kernel
theorem part_bioo : scan (.fork initial deck) 14 f_bioo 4 15481 1954 = true := by decide +kernel
theorem part_bioq : scan (.fork initial deck) 14 f_bioq 4 17481 1956 = true := by decide +kernel
theorem part_bio : scan (.fork initial deck) 15 f_bio 3 1481 194 = true := by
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
    · exact part_bioj
  · apply takeCell
    · decide +kernel
    · exact part_biok
  · apply takeCell
    · decide +kernel
    · exact part_biol
  · apply takeCell
    · decide +kernel
    · exact part_biom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bioo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bioq
  · decide +kernel
  · decide +kernel

theorem part_biph : scan (.fork initial deck) 14 f_biph 4 8581 1957 = true := by decide +kernel
theorem part_bipm : scan (.fork initial deck) 14 f_bipm 4 13581 1962 = true := by decide +kernel
theorem part_bipn : scan (.fork initial deck) 14 f_bipn 4 14581 1963 = true := by decide +kernel
theorem part_bipo : scan (.fork initial deck) 14 f_bipo 4 15581 1964 = true := by decide +kernel
theorem part_bipq : scan (.fork initial deck) 14 f_bipq 4 17581 1966 = true := by decide +kernel
theorem part_bip : scan (.fork initial deck) 15 f_bip 3 1581 195 = true := by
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
    · exact part_biph
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bipm
  · apply takeCell
    · decide +kernel
    · exact part_bipn
  · apply takeCell
    · decide +kernel
    · exact part_bipo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bipq
  · decide +kernel
  · decide +kernel

theorem part_biq : scan (.fork initial deck) 15 f_biq 3 1681 196 = true := by decide +kernel
theorem part_bir : scan (.fork initial deck) 15 f_bir 3 1781 197 = true := by decide +kernel
theorem part_bi : scan (.fork initial deck) 16 f_bi 2 81 18 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_bia
  · apply takeCell
    · decide +kernel
    · exact part_bib
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bih
  · apply takeCell
    · decide +kernel
    · exact part_bii
  · apply takeCell
    · decide +kernel
    · exact part_bij
  · apply takeCell
    · decide +kernel
    · exact part_bik
  · apply takeCell
    · decide +kernel
    · exact part_bil
  · apply takeCell
    · decide +kernel
    · exact part_bim
  · apply takeCell
    · decide +kernel
    · exact part_bin
  · apply takeCell
    · decide +kernel
    · exact part_bio
  · apply takeCell
    · decide +kernel
    · exact part_bip
  · apply takeCell
    · decide +kernel
    · exact part_biq
  · apply takeCell
    · decide +kernel
    · exact part_bir
  · decide +kernel

theorem part_bjd : scan (.fork initial deck) 15 f_bjd 3 391 193 = true := by decide +kernel
theorem part_bje : scan (.fork initial deck) 15 f_bje 3 491 194 = true := by decide +kernel
theorem part_bji : scan (.fork initial deck) 15 f_bji 3 891 198 = true := by decide +kernel
theorem part_bjjb : scan (.fork initial deck) 14 f_bjjb 4 1991 1991 = true := by decide +kernel
theorem part_bjjc : scan (.fork initial deck) 14 f_bjjc 4 2991 1992 = true := by decide +kernel
theorem part_bjjd : scan (.fork initial deck) 14 f_bjjd 4 3991 1993 = true := by decide +kernel
theorem part_bjje : scan (.fork initial deck) 14 f_bjje 4 4991 1994 = true := by decide +kernel
theorem part_bjjf : scan (.fork initial deck) 14 f_bjjf 4 5991 1995 = true := by decide +kernel
theorem part_bjjg : scan (.fork initial deck) 14 f_bjjg 4 6991 1996 = true := by decide +kernel
theorem part_bjjh : scan (.fork initial deck) 14 f_bjjh 4 7991 1997 = true := by decide +kernel
theorem part_bjji : scan (.fork initial deck) 14 f_bjji 4 8991 1998 = true := by decide +kernel
theorem part_bjjj : scan (.fork initial deck) 14 f_bjjj 4 9991 1999 = true := by decide +kernel
theorem part_bjj : scan (.fork initial deck) 15 f_bjj 3 991 199 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjjb
  · apply takeCell
    · decide +kernel
    · exact part_bjjc
  · apply takeCell
    · decide +kernel
    · exact part_bjjd
  · apply takeCell
    · decide +kernel
    · exact part_bjje
  · apply takeCell
    · decide +kernel
    · exact part_bjjf
  · apply takeCell
    · decide +kernel
    · exact part_bjjg
  · apply takeCell
    · decide +kernel
    · exact part_bjjh
  · apply takeCell
    · decide +kernel
    · exact part_bjji
  · apply takeCell
    · decide +kernel
    · exact part_bjjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bjkb : scan (.fork initial deck) 14 f_bjkb 4 2091 2001 = true := by decide +kernel
theorem part_bjkd : scan (.fork initial deck) 14 f_bjkd 4 4091 2003 = true := by decide +kernel
theorem part_bjke : scan (.fork initial deck) 14 f_bjke 4 5091 2004 = true := by decide +kernel
theorem part_bjkf : scan (.fork initial deck) 14 f_bjkf 4 6091 2005 = true := by decide +kernel
theorem part_bjkg : scan (.fork initial deck) 14 f_bjkg 4 7091 2006 = true := by decide +kernel
theorem part_bjkh : scan (.fork initial deck) 14 f_bjkh 4 8091 2007 = true := by decide +kernel
theorem part_bjki : scan (.fork initial deck) 14 f_bjki 4 9091 2008 = true := by decide +kernel
theorem part_bjkj : scan (.fork initial deck) 14 f_bjkj 4 10091 2009 = true := by decide +kernel
theorem part_bjkk : scan (.fork initial deck) 14 f_bjkk 4 11091 2010 = true := by decide +kernel
theorem part_bjkl : scan (.fork initial deck) 14 f_bjkl 4 12091 2011 = true := by decide +kernel
theorem part_bjk : scan (.fork initial deck) 15 f_bjk 3 1091 200 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjkb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjkd
  · apply takeCell
    · decide +kernel
    · exact part_bjke
  · apply takeCell
    · decide +kernel
    · exact part_bjkf
  · apply takeCell
    · decide +kernel
    · exact part_bjkg
  · apply takeCell
    · decide +kernel
    · exact part_bjkh
  · apply takeCell
    · decide +kernel
    · exact part_bjki
  · apply takeCell
    · decide +kernel
    · exact part_bjkj
  · apply takeCell
    · decide +kernel
    · exact part_bjkk
  · apply takeCell
    · decide +kernel
    · exact part_bjkl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bjld : scan (.fork initial deck) 14 f_bjld 4 4191 2013 = true := by decide +kernel
theorem part_bjle : scan (.fork initial deck) 14 f_bjle 4 5191 2014 = true := by decide +kernel
theorem part_bjlf : scan (.fork initial deck) 14 f_bjlf 4 6191 2015 = true := by decide +kernel
theorem part_bjlg : scan (.fork initial deck) 14 f_bjlg 4 7191 2016 = true := by decide +kernel
theorem part_bjlj : scan (.fork initial deck) 14 f_bjlj 4 10191 2019 = true := by decide +kernel
theorem part_bjlk : scan (.fork initial deck) 14 f_bjlk 4 11191 2020 = true := by decide +kernel
theorem part_bjll : scan (.fork initial deck) 14 f_bjll 4 12191 2021 = true := by decide +kernel
theorem part_bjlm : scan (.fork initial deck) 14 f_bjlm 4 13191 2022 = true := by decide +kernel
theorem part_bjl : scan (.fork initial deck) 15 f_bjl 3 1191 201 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjld
  · apply takeCell
    · decide +kernel
    · exact part_bjle
  · apply takeCell
    · decide +kernel
    · exact part_bjlf
  · apply takeCell
    · decide +kernel
    · exact part_bjlg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjlj
  · apply takeCell
    · decide +kernel
    · exact part_bjlk
  · apply takeCell
    · decide +kernel
    · exact part_bjll
  · apply takeCell
    · decide +kernel
    · exact part_bjlm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bjmf : scan (.fork initial deck) 14 f_bjmf 4 6291 2025 = true := by decide +kernel
theorem part_bjmj : scan (.fork initial deck) 14 f_bjmj 4 10291 2029 = true := by decide +kernel
theorem part_bjmk : scan (.fork initial deck) 14 f_bjmk 4 11291 2030 = true := by decide +kernel
theorem part_bjml : scan (.fork initial deck) 14 f_bjml 4 12291 2031 = true := by decide +kernel
theorem part_bjmm : scan (.fork initial deck) 14 f_bjmm 4 13291 2032 = true := by decide +kernel
theorem part_bjm : scan (.fork initial deck) 15 f_bjm 3 1291 202 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjmf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjmj
  · apply takeCell
    · decide +kernel
    · exact part_bjmk
  · apply takeCell
    · decide +kernel
    · exact part_bjml
  · apply takeCell
    · decide +kernel
    · exact part_bjmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bjng : scan (.fork initial deck) 14 f_bjng 4 7391 2036 = true := by decide +kernel
theorem part_bjnj : scan (.fork initial deck) 14 f_bjnj 4 10391 2039 = true := by decide +kernel
theorem part_bjnl : scan (.fork initial deck) 14 f_bjnl 4 12391 2041 = true := by decide +kernel
theorem part_bjnm : scan (.fork initial deck) 14 f_bjnm 4 13391 2042 = true := by decide +kernel
theorem part_bjnn : scan (.fork initial deck) 14 f_bjnn 4 14391 2043 = true := by decide +kernel
theorem part_bjn : scan (.fork initial deck) 15 f_bjn 3 1391 203 = true := by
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
    · exact part_bjng
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjnj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjnl
  · apply takeCell
    · decide +kernel
    · exact part_bjnm
  · apply takeCell
    · decide +kernel
    · exact part_bjnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bjoh : scan (.fork initial deck) 14 f_bjoh 4 8491 2047 = true := by decide +kernel
theorem part_bjoi : scan (.fork initial deck) 14 f_bjoi 4 9491 2048 = true := by decide +kernel
theorem part_bjoj : scan (.fork initial deck) 14 f_bjoj 4 10491 2049 = true := by decide +kernel
theorem part_bjok : scan (.fork initial deck) 14 f_bjok 4 11491 2050 = true := by decide +kernel
theorem part_bjol : scan (.fork initial deck) 14 f_bjol 4 12491 2051 = true := by decide +kernel
theorem part_bjom : scan (.fork initial deck) 14 f_bjom 4 13491 2052 = true := by decide +kernel
theorem part_bjon : scan (.fork initial deck) 14 f_bjon 4 14491 2053 = true := by decide +kernel
theorem part_bjoo : scan (.fork initial deck) 14 f_bjoo 4 15491 2054 = true := by decide +kernel
theorem part_bjo : scan (.fork initial deck) 15 f_bjo 3 1491 204 = true := by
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
    · exact part_bjoh
  · apply takeCell
    · decide +kernel
    · exact part_bjoi
  · apply takeCell
    · decide +kernel
    · exact part_bjoj
  · apply takeCell
    · decide +kernel
    · exact part_bjok
  · apply takeCell
    · decide +kernel
    · exact part_bjol
  · apply takeCell
    · decide +kernel
    · exact part_bjom
  · apply takeCell
    · decide +kernel
    · exact part_bjon
  · apply takeCell
    · decide +kernel
    · exact part_bjoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bjp : scan (.fork initial deck) 15 f_bjp 3 1591 205 = true := by decide +kernel
theorem part_bjqj : scan (.fork initial deck) 14 f_bjqj 4 10691 2069 = true := by decide +kernel
theorem part_bjqo : scan (.fork initial deck) 14 f_bjqo 4 15691 2074 = true := by decide +kernel
theorem part_bjqp : scan (.fork initial deck) 14 f_bjqp 4 16691 2075 = true := by decide +kernel
theorem part_bjqq : scan (.fork initial deck) 14 f_bjqq 4 17691 2076 = true := by decide +kernel
theorem part_bjqr : scan (.fork initial deck) 14 f_bjqr 4 18691 2077 = true := by decide +kernel
theorem part_bjqs : scan (.fork initial deck) 14 f_bjqs 4 19691 2078 = true := by decide +kernel
theorem part_bjq : scan (.fork initial deck) 15 f_bjq 3 1691 206 = true := by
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
    · exact part_bjqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjqo
  · apply takeCell
    · decide +kernel
    · exact part_bjqp
  · apply takeCell
    · decide +kernel
    · exact part_bjqq
  · apply takeCell
    · decide +kernel
    · exact part_bjqr
  · apply takeCell
    · decide +kernel
    · exact part_bjqs

theorem part_bjrj : scan (.fork initial deck) 14 f_bjrj 4 10791 2079 = true := by decide +kernel
theorem part_bjrk : scan (.fork initial deck) 14 f_bjrk 4 11791 2080 = true := by decide +kernel
theorem part_bjrl : scan (.fork initial deck) 14 f_bjrl 4 12791 2081 = true := by decide +kernel
theorem part_bjrn : scan (.fork initial deck) 14 f_bjrn 4 14791 2083 = true := by decide +kernel
theorem part_bjrq : scan (.fork initial deck) 14 f_bjrq 4 17791 2086 = true := by decide +kernel
theorem part_bjrs : scan (.fork initial deck) 14 f_bjrs 4 19791 2088 = true := by decide +kernel
theorem part_bjr : scan (.fork initial deck) 15 f_bjr 3 1791 207 = true := by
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
    · exact part_bjrj
  · apply takeCell
    · decide +kernel
    · exact part_bjrk
  · apply takeCell
    · decide +kernel
    · exact part_bjrl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjrn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjrq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjrs

theorem part_bj : scan (.fork initial deck) 16 f_bj 2 91 19 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bjd
  · apply takeCell
    · decide +kernel
    · exact part_bje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bji
  · apply takeCell
    · decide +kernel
    · exact part_bjj
  · apply takeCell
    · decide +kernel
    · exact part_bjk
  · apply takeCell
    · decide +kernel
    · exact part_bjl
  · apply takeCell
    · decide +kernel
    · exact part_bjm
  · apply takeCell
    · decide +kernel
    · exact part_bjn
  · apply takeCell
    · decide +kernel
    · exact part_bjo
  · apply takeCell
    · decide +kernel
    · exact part_bjp
  · apply takeCell
    · decide +kernel
    · exact part_bjq
  · apply takeCell
    · decide +kernel
    · exact part_bjr
  · decide +kernel

theorem part_bki : scan (.fork initial deck) 15 f_bki 3 901 208 = true := by decide +kernel
theorem part_bkj : scan (.fork initial deck) 15 f_bkj 3 1001 209 = true := by decide +kernel
theorem part_bkkb : scan (.fork initial deck) 14 f_bkkb 4 2101 2101 = true := by decide +kernel
theorem part_bkkc : scan (.fork initial deck) 14 f_bkkc 4 3101 2102 = true := by decide +kernel
theorem part_bkkd : scan (.fork initial deck) 14 f_bkkd 4 4101 2103 = true := by decide +kernel
theorem part_bkke : scan (.fork initial deck) 14 f_bkke 4 5101 2104 = true := by decide +kernel
theorem part_bkkf : scan (.fork initial deck) 14 f_bkkf 4 6101 2105 = true := by decide +kernel
theorem part_bkkj : scan (.fork initial deck) 14 f_bkkj 4 10101 2109 = true := by decide +kernel
theorem part_bkkk : scan (.fork initial deck) 14 f_bkkk 4 11101 2110 = true := by decide +kernel
theorem part_bkk : scan (.fork initial deck) 15 f_bkk 3 1101 210 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkkb
  · apply takeCell
    · decide +kernel
    · exact part_bkkc
  · apply takeCell
    · decide +kernel
    · exact part_bkkd
  · apply takeCell
    · decide +kernel
    · exact part_bkke
  · apply takeCell
    · decide +kernel
    · exact part_bkkf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkkj
  · apply takeCell
    · decide +kernel
    · exact part_bkkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bklb : scan (.fork initial deck) 14 f_bklb 4 2201 2111 = true := by decide +kernel
theorem part_bklc : scan (.fork initial deck) 14 f_bklc 4 3201 2112 = true := by decide +kernel
theorem part_bkld : scan (.fork initial deck) 14 f_bkld 4 4201 2113 = true := by decide +kernel
theorem part_bkle : scan (.fork initial deck) 14 f_bkle 4 5201 2114 = true := by decide +kernel
theorem part_bklg : scan (.fork initial deck) 14 f_bklg 4 7201 2116 = true := by decide +kernel
theorem part_bklj : scan (.fork initial deck) 14 f_bklj 4 10201 2119 = true := by decide +kernel
theorem part_bkl : scan (.fork initial deck) 15 f_bkl 3 1201 211 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bklb
  · apply takeCell
    · decide +kernel
    · exact part_bklc
  · apply takeCell
    · decide +kernel
    · exact part_bkld
  · apply takeCell
    · decide +kernel
    · exact part_bkle
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bklg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bklj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bkm : scan (.fork initial deck) 15 f_bkm 3 1301 212 = true := by decide +kernel
theorem part_bkn : scan (.fork initial deck) 15 f_bkn 3 1401 213 = true := by decide +kernel
theorem part_bko : scan (.fork initial deck) 15 f_bko 3 1501 214 = true := by decide +kernel
theorem part_bkpg : scan (.fork initial deck) 14 f_bkpg 4 7601 2156 = true := by decide +kernel
theorem part_bkph : scan (.fork initial deck) 14 f_bkph 4 8601 2157 = true := by decide +kernel
theorem part_bkpi : scan (.fork initial deck) 14 f_bkpi 4 9601 2158 = true := by decide +kernel
theorem part_bkpj : scan (.fork initial deck) 14 f_bkpj 4 10601 2159 = true := by decide +kernel
theorem part_bkpk : scan (.fork initial deck) 14 f_bkpk 4 11601 2160 = true := by decide +kernel
theorem part_bkpo : scan (.fork initial deck) 14 f_bkpo 4 15601 2164 = true := by decide +kernel
theorem part_bkpp : scan (.fork initial deck) 14 f_bkpp 4 16601 2165 = true := by decide +kernel
theorem part_bkp : scan (.fork initial deck) 15 f_bkp 3 1601 215 = true := by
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
    · exact part_bkpg
  · apply takeCell
    · decide +kernel
    · exact part_bkph
  · apply takeCell
    · decide +kernel
    · exact part_bkpi
  · apply takeCell
    · decide +kernel
    · exact part_bkpj
  · apply takeCell
    · decide +kernel
    · exact part_bkpk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkpo
  · apply takeCell
    · decide +kernel
    · exact part_bkpp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bkqh : scan (.fork initial deck) 14 f_bkqh 4 8701 2167 = true := by decide +kernel
theorem part_bkqi : scan (.fork initial deck) 14 f_bkqi 4 9701 2168 = true := by decide +kernel
theorem part_bkqj : scan (.fork initial deck) 14 f_bkqj 4 10701 2169 = true := by decide +kernel
theorem part_bkqk : scan (.fork initial deck) 14 f_bkqk 4 11701 2170 = true := by decide +kernel
theorem part_bkqq : scan (.fork initial deck) 14 f_bkqq 4 17701 2176 = true := by decide +kernel
theorem part_bkq : scan (.fork initial deck) 15 f_bkq 3 1701 216 = true := by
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
    · exact part_bkqh
  · apply takeCell
    · decide +kernel
    · exact part_bkqi
  · apply takeCell
    · decide +kernel
    · exact part_bkqj
  · apply takeCell
    · decide +kernel
    · exact part_bkqk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkqq
  · decide +kernel
  · decide +kernel

theorem part_bkrh : scan (.fork initial deck) 14 f_bkrh 4 8801 2177 = true := by decide +kernel
theorem part_bkri : scan (.fork initial deck) 14 f_bkri 4 9801 2178 = true := by decide +kernel
theorem part_bkrk : scan (.fork initial deck) 14 f_bkrk 4 11801 2180 = true := by decide +kernel
theorem part_bkrm : scan (.fork initial deck) 14 f_bkrm 4 13801 2182 = true := by decide +kernel
theorem part_bkrn : scan (.fork initial deck) 14 f_bkrn 4 14801 2183 = true := by decide +kernel
theorem part_bkro : scan (.fork initial deck) 14 f_bkro 4 15801 2184 = true := by decide +kernel
theorem part_bkrp : scan (.fork initial deck) 14 f_bkrp 4 16801 2185 = true := by decide +kernel
theorem part_bkrq : scan (.fork initial deck) 14 f_bkrq 4 17801 2186 = true := by decide +kernel
theorem part_bkr : scan (.fork initial deck) 15 f_bkr 3 1801 217 = true := by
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
    · exact part_bkrh
  · apply takeCell
    · decide +kernel
    · exact part_bkri
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkrk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkrm
  · apply takeCell
    · decide +kernel
    · exact part_bkrn
  · apply takeCell
    · decide +kernel
    · exact part_bkro
  · apply takeCell
    · decide +kernel
    · exact part_bkrp
  · apply takeCell
    · decide +kernel
    · exact part_bkrq
  · decide +kernel
  · decide +kernel

theorem part_bksj : scan (.fork initial deck) 14 f_bksj 4 10901 2189 = true := by decide +kernel
theorem part_bksk : scan (.fork initial deck) 14 f_bksk 4 11901 2190 = true := by decide +kernel
theorem part_bkslb : scan (.fork initial deck) 13 f_bkslb 5 22901 21911 = true := by decide +kernel
theorem part_bkslc : scan (.fork initial deck) 13 f_bkslc 5 32901 21912 = true := by decide +kernel
theorem part_bkslh : scan (.fork initial deck) 13 f_bkslh 5 82901 21917 = true := by decide +kernel
theorem part_bksli : scan (.fork initial deck) 13 f_bksli 5 92901 21918 = true := by decide +kernel
theorem part_bksl : scan (.fork initial deck) 14 f_bksl 4 12901 2191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkslb
  · apply takeCell
    · decide +kernel
    · exact part_bkslc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkslh
  · apply takeCell
    · decide +kernel
    · exact part_bksli
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_bksm : scan (.fork initial deck) 14 f_bksm 4 13901 2192 = true := by decide +kernel
theorem part_bkso : scan (.fork initial deck) 14 f_bkso 4 15901 2194 = true := by decide +kernel
theorem part_bksp : scan (.fork initial deck) 14 f_bksp 4 16901 2195 = true := by decide +kernel
theorem part_bksq : scan (.fork initial deck) 14 f_bksq 4 17901 2196 = true := by decide +kernel
theorem part_bksr : scan (.fork initial deck) 14 f_bksr 4 18901 2197 = true := by decide +kernel
theorem part_bkss : scan (.fork initial deck) 14 f_bkss 4 19901 2198 = true := by decide +kernel
theorem part_bks : scan (.fork initial deck) 15 f_bks 3 1901 218 = true := by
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
    · exact part_bksj
  · apply takeCell
    · decide +kernel
    · exact part_bksk
  · apply takeCell
    · decide +kernel
    · exact part_bksl
  · apply takeCell
    · decide +kernel
    · exact part_bksm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_bkso
  · apply takeCell
    · decide +kernel
    · exact part_bksp
  · apply takeCell
    · decide +kernel
    · exact part_bksq
  · apply takeCell
    · decide +kernel
    · exact part_bksr
  · apply takeCell
    · decide +kernel
    · exact part_bkss

theorem part_bk : scan (.fork initial deck) 16 f_bk 2 101 20 = true := by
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
    · exact part_bki
  · apply takeCell
    · decide +kernel
    · exact part_bkj
  · apply takeCell
    · decide +kernel
    · exact part_bkk
  · apply takeCell
    · decide +kernel
    · exact part_bkl
  · apply takeCell
    · decide +kernel
    · exact part_bkm
  · apply takeCell
    · decide +kernel
    · exact part_bkn
  · apply takeCell
    · decide +kernel
    · exact part_bko
  · apply takeCell
    · decide +kernel
    · exact part_bkp
  · apply takeCell
    · decide +kernel
    · exact part_bkq
  · apply takeCell
    · decide +kernel
    · exact part_bkr
  · apply takeCell
    · decide +kernel
    · exact part_bks

theorem part_b : scan (.fork initial deck) 17 f_b 1 1 1 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ba
  · apply takeCell
    · decide +kernel
    · exact part_bb
  · apply takeCell
    · decide +kernel
    · exact part_bc
  · apply takeCell
    · decide +kernel
    · exact part_bd
  · apply takeCell
    · decide +kernel
    · exact part_be
  · apply takeCell
    · decide +kernel
    · exact part_bf
  · apply takeCell
    · decide +kernel
    · exact part_bg
  · apply takeCell
    · decide +kernel
    · exact part_bh
  · apply takeCell
    · decide +kernel
    · exact part_bi
  · apply takeCell
    · decide +kernel
    · exact part_bj
  · apply takeCell
    · decide +kernel
    · exact part_bk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Exacts
