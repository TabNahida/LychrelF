import PeakTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Peaks
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_nag : scan (.fork initial deck) 15 f_nag 3 613 1306 = true := by decide +kernel
theorem part_nahi : scan (.fork initial deck) 14 f_nahi 4 8713 13078 = true := by decide +kernel
theorem part_nahj : scan (.fork initial deck) 14 f_nahj 4 9713 13079 = true := by decide +kernel
theorem part_nahk : scan (.fork initial deck) 14 f_nahk 4 10713 13080 = true := by decide +kernel
theorem part_nah : scan (.fork initial deck) 15 f_nah 3 713 1307 = true := by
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
    · exact part_nahi
  · apply takeCell
    · decide +kernel
    · exact part_nahj
  · apply takeCell
    · decide +kernel
    · exact part_nahk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nai : scan (.fork initial deck) 15 f_nai 3 813 1308 = true := by decide +kernel
theorem part_naja : scan (.fork initial deck) 14 f_naja 4 913 13090 = true := by decide +kernel
theorem part_naje : scan (.fork initial deck) 14 f_naje 4 4913 13094 = true := by decide +kernel
theorem part_najf : scan (.fork initial deck) 14 f_najf 4 5913 13095 = true := by decide +kernel
theorem part_naji : scan (.fork initial deck) 14 f_naji 4 8913 13098 = true := by decide +kernel
theorem part_najj : scan (.fork initial deck) 14 f_najj 4 9913 13099 = true := by decide +kernel
theorem part_najk : scan (.fork initial deck) 14 f_najk 4 10913 13100 = true := by decide +kernel
theorem part_najl : scan (.fork initial deck) 14 f_najl 4 11913 13101 = true := by decide +kernel
theorem part_najnb : scan (.fork initial deck) 13 f_najnb 5 23913 131031 = true := by decide +kernel
theorem part_najnj : scan (.fork initial deck) 13 f_najnj 5 103913 131039 = true := by decide +kernel
theorem part_najnk : scan (.fork initial deck) 13 f_najnk 5 113913 131040 = true := by decide +kernel
theorem part_najn : scan (.fork initial deck) 14 f_najn 4 13913 13103 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_najnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_najnj
  · apply takeCell
    · decide +kernel
    · exact part_najnk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_naj : scan (.fork initial deck) 15 f_naj 3 913 1309 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_naja
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naje
  · apply takeCell
    · decide +kernel
    · exact part_najf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naji
  · apply takeCell
    · decide +kernel
    · exact part_najj
  · apply takeCell
    · decide +kernel
    · exact part_najk
  · apply takeCell
    · decide +kernel
    · exact part_najl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_najn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nak : scan (.fork initial deck) 15 f_nak 3 1013 1310 = true := by decide +kernel
theorem part_nala : scan (.fork initial deck) 14 f_nala 4 1113 13110 = true := by decide +kernel
theorem part_nalb : scan (.fork initial deck) 14 f_nalb 4 2113 13111 = true := by decide +kernel
theorem part_nalc : scan (.fork initial deck) 14 f_nalc 4 3113 13112 = true := by decide +kernel
theorem part_nalf : scan (.fork initial deck) 14 f_nalf 4 6113 13115 = true := by decide +kernel
theorem part_nalg : scan (.fork initial deck) 14 f_nalg 4 7113 13116 = true := by decide +kernel
theorem part_nalh : scan (.fork initial deck) 14 f_nalh 4 8113 13117 = true := by decide +kernel
theorem part_nall : scan (.fork initial deck) 14 f_nall 4 12113 13121 = true := by decide +kernel
theorem part_naln : scan (.fork initial deck) 14 f_naln 4 14113 13123 = true := by decide +kernel
theorem part_nalo : scan (.fork initial deck) 14 f_nalo 4 15113 13124 = true := by decide +kernel
theorem part_nalp : scan (.fork initial deck) 14 f_nalp 4 16113 13125 = true := by decide +kernel
theorem part_nalq : scan (.fork initial deck) 14 f_nalq 4 17113 13126 = true := by decide +kernel
theorem part_nal : scan (.fork initial deck) 15 f_nal 3 1113 1311 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nala
  · apply takeCell
    · decide +kernel
    · exact part_nalb
  · apply takeCell
    · decide +kernel
    · exact part_nalc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nalf
  · apply takeCell
    · decide +kernel
    · exact part_nalg
  · apply takeCell
    · decide +kernel
    · exact part_nalh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nall
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naln
  · apply takeCell
    · decide +kernel
    · exact part_nalo
  · apply takeCell
    · decide +kernel
    · exact part_nalp
  · apply takeCell
    · decide +kernel
    · exact part_nalq
  · decide +kernel
  · decide +kernel

theorem part_nam : scan (.fork initial deck) 15 f_nam 3 1213 1312 = true := by decide +kernel
theorem part_nane : scan (.fork initial deck) 14 f_nane 4 5313 13134 = true := by decide +kernel
theorem part_nanf : scan (.fork initial deck) 14 f_nanf 4 6313 13135 = true := by decide +kernel
theorem part_nani : scan (.fork initial deck) 14 f_nani 4 9313 13138 = true := by decide +kernel
theorem part_nanj : scan (.fork initial deck) 14 f_nanj 4 10313 13139 = true := by decide +kernel
theorem part_nank : scan (.fork initial deck) 14 f_nank 4 11313 13140 = true := by decide +kernel
theorem part_nanr : scan (.fork initial deck) 14 f_nanr 4 18313 13147 = true := by decide +kernel
theorem part_nan : scan (.fork initial deck) 15 f_nan 3 1313 1313 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nane
  · apply takeCell
    · decide +kernel
    · exact part_nanf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nani
  · apply takeCell
    · decide +kernel
    · exact part_nanj
  · apply takeCell
    · decide +kernel
    · exact part_nank
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nanr
  · decide +kernel

theorem part_nao : scan (.fork initial deck) 15 f_nao 3 1413 1314 = true := by decide +kernel
theorem part_napf : scan (.fork initial deck) 14 f_napf 4 6513 13155 = true := by decide +kernel
theorem part_napg : scan (.fork initial deck) 14 f_napg 4 7513 13156 = true := by decide +kernel
theorem part_napi : scan (.fork initial deck) 14 f_napi 4 9513 13158 = true := by decide +kernel
theorem part_napn : scan (.fork initial deck) 14 f_napn 4 14513 13163 = true := by decide +kernel
theorem part_napo : scan (.fork initial deck) 14 f_napo 4 15513 13164 = true := by decide +kernel
theorem part_napp : scan (.fork initial deck) 14 f_napp 4 16513 13165 = true := by decide +kernel
theorem part_napq : scan (.fork initial deck) 14 f_napq 4 17513 13166 = true := by decide +kernel
theorem part_napr : scan (.fork initial deck) 14 f_napr 4 18513 13167 = true := by decide +kernel
theorem part_naps : scan (.fork initial deck) 14 f_naps 4 19513 13168 = true := by decide +kernel
theorem part_nap : scan (.fork initial deck) 15 f_nap 3 1513 1315 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_napf
  · apply takeCell
    · decide +kernel
    · exact part_napg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_napi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_napn
  · apply takeCell
    · decide +kernel
    · exact part_napo
  · apply takeCell
    · decide +kernel
    · exact part_napp
  · apply takeCell
    · decide +kernel
    · exact part_napq
  · apply takeCell
    · decide +kernel
    · exact part_napr
  · apply takeCell
    · decide +kernel
    · exact part_naps

theorem part_naqb : scan (.fork initial deck) 14 f_naqb 4 2613 13161 = true := by decide +kernel
theorem part_naqdd : scan (.fork initial deck) 13 f_naqdd 5 34613 131633 = true := by decide +kernel
theorem part_naqd : scan (.fork initial deck) 14 f_naqd 4 4613 13163 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naqdd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_naqf : scan (.fork initial deck) 14 f_naqf 4 6613 13165 = true := by decide +kernel
theorem part_naqj : scan (.fork initial deck) 14 f_naqj 4 10613 13169 = true := by decide +kernel
theorem part_naq : scan (.fork initial deck) 15 f_naq 3 1613 1316 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naqb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naqd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naqf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_naqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nari : scan (.fork initial deck) 14 f_nari 4 9713 13178 = true := by decide +kernel
theorem part_narj : scan (.fork initial deck) 14 f_narj 4 10713 13179 = true := by decide +kernel
theorem part_narq : scan (.fork initial deck) 14 f_narq 4 17713 13186 = true := by decide +kernel
theorem part_nar : scan (.fork initial deck) 15 f_nar 3 1713 1317 = true := by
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
    · exact part_nari
  · apply takeCell
    · decide +kernel
    · exact part_narj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_narq
  · decide +kernel
  · decide +kernel

theorem part_nasa : scan (.fork initial deck) 14 f_nasa 4 1813 13180 = true := by decide +kernel
theorem part_nase : scan (.fork initial deck) 14 f_nase 4 5813 13184 = true := by decide +kernel
theorem part_nasj : scan (.fork initial deck) 14 f_nasj 4 10813 13189 = true := by decide +kernel
theorem part_nasn : scan (.fork initial deck) 14 f_nasn 4 14813 13193 = true := by decide +kernel
theorem part_nas : scan (.fork initial deck) 15 f_nas 3 1813 1318 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nasa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nase
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nasj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nasn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_na : scan (.fork initial deck) 16 f_na 2 13 130 = true := by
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
    · exact part_nag
  · apply takeCell
    · decide +kernel
    · exact part_nah
  · apply takeCell
    · decide +kernel
    · exact part_nai
  · apply takeCell
    · decide +kernel
    · exact part_naj
  · apply takeCell
    · decide +kernel
    · exact part_nak
  · apply takeCell
    · decide +kernel
    · exact part_nal
  · apply takeCell
    · decide +kernel
    · exact part_nam
  · apply takeCell
    · decide +kernel
    · exact part_nan
  · apply takeCell
    · decide +kernel
    · exact part_nao
  · apply takeCell
    · decide +kernel
    · exact part_nap
  · apply takeCell
    · decide +kernel
    · exact part_naq
  · apply takeCell
    · decide +kernel
    · exact part_nar
  · apply takeCell
    · decide +kernel
    · exact part_nas

theorem part_nba : scan (.fork initial deck) 15 f_nba 3 23 1310 = true := by decide +kernel
theorem part_nbbn : scan (.fork initial deck) 14 f_nbbn 4 13123 13123 = true := by decide +kernel
theorem part_nbbo : scan (.fork initial deck) 14 f_nbbo 4 14123 13124 = true := by decide +kernel
theorem part_nbbq : scan (.fork initial deck) 14 f_nbbq 4 16123 13126 = true := by decide +kernel
theorem part_nbbr : scan (.fork initial deck) 14 f_nbbr 4 17123 13127 = true := by decide +kernel
theorem part_nbb : scan (.fork initial deck) 15 f_nbb 3 123 1311 = true := by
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
    · exact part_nbbn
  · apply takeCell
    · decide +kernel
    · exact part_nbbo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbbq
  · apply takeCell
    · decide +kernel
    · exact part_nbbr
  · decide +kernel

theorem part_nbcb : scan (.fork initial deck) 14 f_nbcb 4 1223 13121 = true := by decide +kernel
theorem part_nbcc : scan (.fork initial deck) 14 f_nbcc 4 2223 13122 = true := by decide +kernel
theorem part_nbcd : scan (.fork initial deck) 14 f_nbcd 4 3223 13123 = true := by decide +kernel
theorem part_nbcg : scan (.fork initial deck) 14 f_nbcg 4 6223 13126 = true := by decide +kernel
theorem part_nbck : scan (.fork initial deck) 14 f_nbck 4 10223 13130 = true := by decide +kernel
theorem part_nbc : scan (.fork initial deck) 15 f_nbc 3 223 1312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbcb
  · apply takeCell
    · decide +kernel
    · exact part_nbcc
  · apply takeCell
    · decide +kernel
    · exact part_nbcd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nbdc : scan (.fork initial deck) 14 f_nbdc 4 2323 13132 = true := by decide +kernel
theorem part_nbdg : scan (.fork initial deck) 14 f_nbdg 4 6323 13136 = true := by decide +kernel
theorem part_nbdh : scan (.fork initial deck) 14 f_nbdh 4 7323 13137 = true := by decide +kernel
theorem part_nbdi : scan (.fork initial deck) 14 f_nbdi 4 8323 13138 = true := by decide +kernel
theorem part_nbdo : scan (.fork initial deck) 14 f_nbdo 4 14323 13144 = true := by decide +kernel
theorem part_nbd : scan (.fork initial deck) 15 f_nbd 3 323 1313 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbdc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbdg
  · apply takeCell
    · decide +kernel
    · exact part_nbdh
  · apply takeCell
    · decide +kernel
    · exact part_nbdi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbdo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nbea : scan (.fork initial deck) 14 f_nbea 4 423 13140 = true := by decide +kernel
theorem part_nbeb : scan (.fork initial deck) 14 f_nbeb 4 1423 13141 = true := by decide +kernel
theorem part_nbed : scan (.fork initial deck) 14 f_nbed 4 3423 13143 = true := by decide +kernel
theorem part_nbee : scan (.fork initial deck) 14 f_nbee 4 4423 13144 = true := by decide +kernel
theorem part_nbeh : scan (.fork initial deck) 14 f_nbeh 4 7423 13147 = true := by decide +kernel
theorem part_nbei : scan (.fork initial deck) 14 f_nbei 4 8423 13148 = true := by decide +kernel
theorem part_nbek : scan (.fork initial deck) 14 f_nbek 4 10423 13150 = true := by decide +kernel
theorem part_nbem : scan (.fork initial deck) 14 f_nbem 4 12423 13152 = true := by decide +kernel
theorem part_nbeo : scan (.fork initial deck) 14 f_nbeo 4 14423 13154 = true := by decide +kernel
theorem part_nbe : scan (.fork initial deck) 15 f_nbe 3 423 1314 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nbea
  · apply takeCell
    · decide +kernel
    · exact part_nbeb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbed
  · apply takeCell
    · decide +kernel
    · exact part_nbee
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbeh
  · apply takeCell
    · decide +kernel
    · exact part_nbei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbeo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nbf : scan (.fork initial deck) 15 f_nbf 3 523 1315 = true := by decide +kernel
theorem part_nbgb : scan (.fork initial deck) 14 f_nbgb 4 1623 13161 = true := by decide +kernel
theorem part_nbgc : scan (.fork initial deck) 14 f_nbgc 4 2623 13162 = true := by decide +kernel
theorem part_nbgk : scan (.fork initial deck) 14 f_nbgk 4 10623 13170 = true := by decide +kernel
theorem part_nbgo : scan (.fork initial deck) 14 f_nbgo 4 14623 13174 = true := by decide +kernel
theorem part_nbg : scan (.fork initial deck) 15 f_nbg 3 623 1316 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbgb
  · apply takeCell
    · decide +kernel
    · exact part_nbgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nbh : scan (.fork initial deck) 15 f_nbh 3 723 1317 = true := by decide +kernel
theorem part_nbi : scan (.fork initial deck) 15 f_nbi 3 823 1318 = true := by decide +kernel
theorem part_nbj : scan (.fork initial deck) 15 f_nbj 3 923 1319 = true := by decide +kernel
theorem part_nbkb : scan (.fork initial deck) 14 f_nbkb 4 2023 13201 = true := by decide +kernel
theorem part_nbkc : scan (.fork initial deck) 14 f_nbkc 4 3023 13202 = true := by decide +kernel
theorem part_nbkj : scan (.fork initial deck) 14 f_nbkj 4 10023 13209 = true := by decide +kernel
theorem part_nbkn : scan (.fork initial deck) 14 f_nbkn 4 14023 13213 = true := by decide +kernel
theorem part_nbk : scan (.fork initial deck) 15 f_nbk 3 1023 1320 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbkb
  · apply takeCell
    · decide +kernel
    · exact part_nbkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbkn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nbo : scan (.fork initial deck) 15 f_nbo 3 1423 1324 = true := by decide +kernel
theorem part_nbp : scan (.fork initial deck) 15 f_nbp 3 1523 1325 = true := by decide +kernel
theorem part_nbq : scan (.fork initial deck) 15 f_nbq 3 1623 1326 = true := by decide +kernel
theorem part_nbs : scan (.fork initial deck) 15 f_nbs 3 1823 1328 = true := by decide +kernel
theorem part_nb : scan (.fork initial deck) 16 f_nb 2 23 131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nba
  · apply takeCell
    · decide +kernel
    · exact part_nbb
  · apply takeCell
    · decide +kernel
    · exact part_nbc
  · apply takeCell
    · decide +kernel
    · exact part_nbd
  · apply takeCell
    · decide +kernel
    · exact part_nbe
  · apply takeCell
    · decide +kernel
    · exact part_nbf
  · apply takeCell
    · decide +kernel
    · exact part_nbg
  · apply takeCell
    · decide +kernel
    · exact part_nbh
  · apply takeCell
    · decide +kernel
    · exact part_nbi
  · apply takeCell
    · decide +kernel
    · exact part_nbj
  · apply takeCell
    · decide +kernel
    · exact part_nbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbo
  · apply takeCell
    · decide +kernel
    · exact part_nbp
  · apply takeCell
    · decide +kernel
    · exact part_nbq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nbs

theorem part_ncd : scan (.fork initial deck) 15 f_ncd 3 333 1323 = true := by decide +kernel
theorem part_nce : scan (.fork initial deck) 15 f_nce 3 433 1324 = true := by decide +kernel
theorem part_ncj : scan (.fork initial deck) 15 f_ncj 3 933 1329 = true := by decide +kernel
theorem part_ncn : scan (.fork initial deck) 15 f_ncn 3 1333 1333 = true := by decide +kernel
theorem part_nco : scan (.fork initial deck) 15 f_nco 3 1433 1334 = true := by decide +kernel
theorem part_ncs : scan (.fork initial deck) 15 f_ncs 3 1833 1338 = true := by decide +kernel
theorem part_nc : scan (.fork initial deck) 16 f_nc 2 33 132 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ncd
  · apply takeCell
    · decide +kernel
    · exact part_nce
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ncj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ncn
  · apply takeCell
    · decide +kernel
    · exact part_nco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ncs

theorem part_nd : scan (.fork initial deck) 16 f_nd 2 43 133 = true := by decide +kernel
theorem part_nej : scan (.fork initial deck) 15 f_nej 3 953 1349 = true := by decide +kernel
theorem part_nen : scan (.fork initial deck) 15 f_nen 3 1353 1353 = true := by decide +kernel
theorem part_neo : scan (.fork initial deck) 15 f_neo 3 1453 1354 = true := by decide +kernel
theorem part_ner : scan (.fork initial deck) 15 f_ner 3 1753 1357 = true := by decide +kernel
theorem part_nes : scan (.fork initial deck) 15 f_nes 3 1853 1358 = true := by decide +kernel
theorem part_ne : scan (.fork initial deck) 16 f_ne 2 53 134 = true := by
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
    · exact part_nej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nen
  · apply takeCell
    · decide +kernel
    · exact part_neo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ner
  · apply takeCell
    · decide +kernel
    · exact part_nes

theorem part_nfa : scan (.fork initial deck) 15 f_nfa 3 63 1350 = true := by decide +kernel
theorem part_nfbsb : scan (.fork initial deck) 13 f_nfbsb 5 28163 135281 = true := by decide +kernel
theorem part_nfbsf : scan (.fork initial deck) 13 f_nfbsf 5 68163 135285 = true := by decide +kernel
theorem part_nfbs : scan (.fork initial deck) 14 f_nfbs 4 18163 13528 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfbsb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfbsf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nfb : scan (.fork initial deck) 15 f_nfb 3 163 1351 = true := by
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
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfbs

theorem part_nfcb : scan (.fork initial deck) 14 f_nfcb 4 1263 13521 = true := by decide +kernel
theorem part_nfcc : scan (.fork initial deck) 14 f_nfcc 4 2263 13522 = true := by decide +kernel
theorem part_nfcd : scan (.fork initial deck) 14 f_nfcd 4 3263 13523 = true := by decide +kernel
theorem part_nfcgc : scan (.fork initial deck) 13 f_nfcgc 5 26263 135262 = true := by decide +kernel
theorem part_nfcgk : scan (.fork initial deck) 13 f_nfcgk 5 106263 135270 = true := by decide +kernel
theorem part_nfcgo : scan (.fork initial deck) 13 f_nfcgo 5 146263 135274 = true := by decide +kernel
theorem part_nfcg : scan (.fork initial deck) 14 f_nfcg 4 6263 13526 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfcgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfcgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfcgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nfck : scan (.fork initial deck) 14 f_nfck 4 10263 13530 = true := by decide +kernel
theorem part_nfco : scan (.fork initial deck) 14 f_nfco 4 14263 13534 = true := by decide +kernel
theorem part_nfc : scan (.fork initial deck) 15 f_nfc 3 263 1352 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfcb
  · apply takeCell
    · decide +kernel
    · exact part_nfcc
  · apply takeCell
    · decide +kernel
    · exact part_nfcd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nfd : scan (.fork initial deck) 15 f_nfd 3 363 1353 = true := by decide +kernel
theorem part_nff : scan (.fork initial deck) 15 f_nff 3 563 1355 = true := by decide +kernel
theorem part_nfgd : scan (.fork initial deck) 14 f_nfgd 4 3663 13563 = true := by decide +kernel
theorem part_nfgf : scan (.fork initial deck) 14 f_nfgf 4 5663 13565 = true := by decide +kernel
theorem part_nfgg : scan (.fork initial deck) 14 f_nfgg 4 6663 13566 = true := by decide +kernel
theorem part_nfgh : scan (.fork initial deck) 14 f_nfgh 4 7663 13567 = true := by decide +kernel
theorem part_nfgm : scan (.fork initial deck) 14 f_nfgm 4 12663 13572 = true := by decide +kernel
theorem part_nfgo : scan (.fork initial deck) 14 f_nfgo 4 14663 13574 = true := by decide +kernel
theorem part_nfg : scan (.fork initial deck) 15 f_nfg 3 663 1356 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfgd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfgf
  · apply takeCell
    · decide +kernel
    · exact part_nfgg
  · apply takeCell
    · decide +kernel
    · exact part_nfgh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfgm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nfhd : scan (.fork initial deck) 14 f_nfhd 4 3763 13573 = true := by decide +kernel
theorem part_nfhe : scan (.fork initial deck) 14 f_nfhe 4 4763 13574 = true := by decide +kernel
theorem part_nfhm : scan (.fork initial deck) 14 f_nfhm 4 12763 13582 = true := by decide +kernel
theorem part_nfho : scan (.fork initial deck) 14 f_nfho 4 14763 13584 = true := by decide +kernel
theorem part_nfh : scan (.fork initial deck) 15 f_nfh 3 763 1357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfhd
  · apply takeCell
    · decide +kernel
    · exact part_nfhe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfhm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nfj : scan (.fork initial deck) 15 f_nfj 3 963 1359 = true := by decide +kernel
theorem part_nfk : scan (.fork initial deck) 15 f_nfk 3 1063 1360 = true := by decide +kernel
theorem part_nfl : scan (.fork initial deck) 15 f_nfl 3 1163 1361 = true := by decide +kernel
theorem part_nfn : scan (.fork initial deck) 15 f_nfn 3 1363 1363 = true := by decide +kernel
theorem part_nfo : scan (.fork initial deck) 15 f_nfo 3 1463 1364 = true := by decide +kernel
theorem part_nfp : scan (.fork initial deck) 15 f_nfp 3 1563 1365 = true := by decide +kernel
theorem part_nfq : scan (.fork initial deck) 15 f_nfq 3 1663 1366 = true := by decide +kernel
theorem part_nfsf : scan (.fork initial deck) 14 f_nfsf 4 6863 13685 = true := by decide +kernel
theorem part_nfsg : scan (.fork initial deck) 14 f_nfsg 4 7863 13686 = true := by decide +kernel
theorem part_nfsk : scan (.fork initial deck) 14 f_nfsk 4 11863 13690 = true := by decide +kernel
theorem part_nfso : scan (.fork initial deck) 14 f_nfso 4 15863 13694 = true := by decide +kernel
theorem part_nfsr : scan (.fork initial deck) 14 f_nfsr 4 18863 13697 = true := by decide +kernel
theorem part_nfss : scan (.fork initial deck) 14 f_nfss 4 19863 13698 = true := by decide +kernel
theorem part_nfs : scan (.fork initial deck) 15 f_nfs 3 1863 1368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfsf
  · apply takeCell
    · decide +kernel
    · exact part_nfsg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfsk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfso
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfsr
  · apply takeCell
    · decide +kernel
    · exact part_nfss

theorem part_nf : scan (.fork initial deck) 16 f_nf 2 63 135 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nfa
  · apply takeCell
    · decide +kernel
    · exact part_nfb
  · apply takeCell
    · decide +kernel
    · exact part_nfc
  · apply takeCell
    · decide +kernel
    · exact part_nfd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nff
  · apply takeCell
    · decide +kernel
    · exact part_nfg
  · apply takeCell
    · decide +kernel
    · exact part_nfh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfj
  · apply takeCell
    · decide +kernel
    · exact part_nfk
  · apply takeCell
    · decide +kernel
    · exact part_nfl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfn
  · apply takeCell
    · decide +kernel
    · exact part_nfo
  · apply takeCell
    · decide +kernel
    · exact part_nfp
  · apply takeCell
    · decide +kernel
    · exact part_nfq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nfs

theorem part_ngc : scan (.fork initial deck) 15 f_ngc 3 273 1362 = true := by decide +kernel
theorem part_ngd : scan (.fork initial deck) 15 f_ngd 3 373 1363 = true := by decide +kernel
theorem part_ngea : scan (.fork initial deck) 14 f_ngea 4 473 13640 = true := by decide +kernel
theorem part_ngeb : scan (.fork initial deck) 14 f_ngeb 4 1473 13641 = true := by decide +kernel
theorem part_ngei : scan (.fork initial deck) 14 f_ngei 4 8473 13648 = true := by decide +kernel
theorem part_ngej : scan (.fork initial deck) 14 f_ngej 4 9473 13649 = true := by decide +kernel
theorem part_ngek : scan (.fork initial deck) 14 f_ngek 4 10473 13650 = true := by decide +kernel
theorem part_nge : scan (.fork initial deck) 15 f_nge 3 473 1364 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ngea
  · apply takeCell
    · decide +kernel
    · exact part_ngeb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngei
  · apply takeCell
    · decide +kernel
    · exact part_ngej
  · apply takeCell
    · decide +kernel
    · exact part_ngek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ngg : scan (.fork initial deck) 15 f_ngg 3 673 1366 = true := by decide +kernel
theorem part_ngh : scan (.fork initial deck) 15 f_ngh 3 773 1367 = true := by decide +kernel
theorem part_ngi : scan (.fork initial deck) 15 f_ngi 3 873 1368 = true := by decide +kernel
theorem part_ngjc : scan (.fork initial deck) 14 f_ngjc 4 2973 13692 = true := by decide +kernel
theorem part_ngjf : scan (.fork initial deck) 14 f_ngjf 4 5973 13695 = true := by decide +kernel
theorem part_ngjg : scan (.fork initial deck) 14 f_ngjg 4 6973 13696 = true := by decide +kernel
theorem part_ngjh : scan (.fork initial deck) 14 f_ngjh 4 7973 13697 = true := by decide +kernel
theorem part_ngji : scan (.fork initial deck) 14 f_ngji 4 8973 13698 = true := by decide +kernel
theorem part_ngjj : scan (.fork initial deck) 14 f_ngjj 4 9973 13699 = true := by decide +kernel
theorem part_ngjk : scan (.fork initial deck) 14 f_ngjk 4 10973 13700 = true := by decide +kernel
theorem part_ngjl : scan (.fork initial deck) 14 f_ngjl 4 11973 13701 = true := by decide +kernel
theorem part_ngjq : scan (.fork initial deck) 14 f_ngjq 4 16973 13706 = true := by decide +kernel
theorem part_ngj : scan (.fork initial deck) 15 f_ngj 3 973 1369 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngjf
  · apply takeCell
    · decide +kernel
    · exact part_ngjg
  · apply takeCell
    · decide +kernel
    · exact part_ngjh
  · apply takeCell
    · decide +kernel
    · exact part_ngji
  · apply takeCell
    · decide +kernel
    · exact part_ngjj
  · apply takeCell
    · decide +kernel
    · exact part_ngjk
  · apply takeCell
    · decide +kernel
    · exact part_ngjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngjq
  · decide +kernel
  · decide +kernel

theorem part_ngm : scan (.fork initial deck) 15 f_ngm 3 1273 1372 = true := by decide +kernel
theorem part_ngp : scan (.fork initial deck) 15 f_ngp 3 1573 1375 = true := by decide +kernel
theorem part_ngr : scan (.fork initial deck) 15 f_ngr 3 1773 1377 = true := by decide +kernel
theorem part_ngs : scan (.fork initial deck) 15 f_ngs 3 1873 1378 = true := by decide +kernel
theorem part_ng : scan (.fork initial deck) 16 f_ng 2 73 136 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngc
  · apply takeCell
    · decide +kernel
    · exact part_ngd
  · apply takeCell
    · decide +kernel
    · exact part_nge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngg
  · apply takeCell
    · decide +kernel
    · exact part_ngh
  · apply takeCell
    · decide +kernel
    · exact part_ngi
  · apply takeCell
    · decide +kernel
    · exact part_ngj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ngr
  · apply takeCell
    · decide +kernel
    · exact part_ngs

theorem part_nhaa : scan (.fork initial deck) 14 f_nhaa 4 83 13700 = true := by decide +kernel
theorem part_nhad : scan (.fork initial deck) 14 f_nhad 4 3083 13703 = true := by decide +kernel
theorem part_nhae : scan (.fork initial deck) 14 f_nhae 4 4083 13704 = true := by decide +kernel
theorem part_nha : scan (.fork initial deck) 15 f_nha 3 83 1370 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nhaa
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nhad
  · apply takeCell
    · decide +kernel
    · exact part_nhae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nhc : scan (.fork initial deck) 15 f_nhc 3 283 1372 = true := by decide +kernel
theorem part_nhe : scan (.fork initial deck) 15 f_nhe 3 483 1374 = true := by decide +kernel
theorem part_nhf : scan (.fork initial deck) 15 f_nhf 3 583 1375 = true := by decide +kernel
theorem part_nhg : scan (.fork initial deck) 15 f_nhg 3 683 1376 = true := by decide +kernel
theorem part_nhi : scan (.fork initial deck) 15 f_nhi 3 883 1378 = true := by decide +kernel
theorem part_nhm : scan (.fork initial deck) 15 f_nhm 3 1283 1382 = true := by decide +kernel
theorem part_nho : scan (.fork initial deck) 15 f_nho 3 1483 1384 = true := by decide +kernel
theorem part_nhp : scan (.fork initial deck) 15 f_nhp 3 1583 1385 = true := by decide +kernel
theorem part_nh : scan (.fork initial deck) 16 f_nh 2 83 137 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nha
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nhc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nhe
  · apply takeCell
    · decide +kernel
    · exact part_nhf
  · apply takeCell
    · decide +kernel
    · exact part_nhg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nhm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nho
  · apply takeCell
    · decide +kernel
    · exact part_nhp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_niq : scan (.fork initial deck) 15 f_niq 3 1693 1396 = true := by decide +kernel
theorem part_nir : scan (.fork initial deck) 15 f_nir 3 1793 1397 = true := by decide +kernel
theorem part_nis : scan (.fork initial deck) 15 f_nis 3 1893 1398 = true := by decide +kernel
theorem part_ni : scan (.fork initial deck) 16 f_ni 2 93 138 = true := by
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
    · exact part_niq
  · apply takeCell
    · decide +kernel
    · exact part_nir
  · apply takeCell
    · decide +kernel
    · exact part_nis

theorem part_njc : scan (.fork initial deck) 15 f_njc 3 303 1392 = true := by decide +kernel
theorem part_njf : scan (.fork initial deck) 15 f_njf 3 603 1395 = true := by decide +kernel
theorem part_njg : scan (.fork initial deck) 15 f_njg 3 703 1396 = true := by decide +kernel
theorem part_njh : scan (.fork initial deck) 15 f_njh 3 803 1397 = true := by decide +kernel
theorem part_nji : scan (.fork initial deck) 15 f_nji 3 903 1398 = true := by decide +kernel
theorem part_njjj : scan (.fork initial deck) 14 f_njjj 4 10003 13999 = true := by decide +kernel
theorem part_njjm : scan (.fork initial deck) 14 f_njjm 4 13003 14002 = true := by decide +kernel
theorem part_njjn : scan (.fork initial deck) 14 f_njjn 4 14003 14003 = true := by decide +kernel
theorem part_njjo : scan (.fork initial deck) 14 f_njjo 4 15003 14004 = true := by decide +kernel
theorem part_njjp : scan (.fork initial deck) 14 f_njjp 4 16003 14005 = true := by decide +kernel
theorem part_njjq : scan (.fork initial deck) 14 f_njjq 4 17003 14006 = true := by decide +kernel
theorem part_njjs : scan (.fork initial deck) 14 f_njjs 4 19003 14008 = true := by decide +kernel
theorem part_njj : scan (.fork initial deck) 15 f_njj 3 1003 1399 = true := by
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
    · exact part_njjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njjm
  · apply takeCell
    · decide +kernel
    · exact part_njjn
  · apply takeCell
    · decide +kernel
    · exact part_njjo
  · apply takeCell
    · decide +kernel
    · exact part_njjp
  · apply takeCell
    · decide +kernel
    · exact part_njjq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njjs

theorem part_njkb : scan (.fork initial deck) 14 f_njkb 4 2103 14001 = true := by decide +kernel
theorem part_njkc : scan (.fork initial deck) 14 f_njkc 4 3103 14002 = true := by decide +kernel
theorem part_njke : scan (.fork initial deck) 14 f_njke 4 5103 14004 = true := by decide +kernel
theorem part_njkf : scan (.fork initial deck) 14 f_njkf 4 6103 14005 = true := by decide +kernel
theorem part_njkg : scan (.fork initial deck) 14 f_njkg 4 7103 14006 = true := by decide +kernel
theorem part_njkh : scan (.fork initial deck) 14 f_njkh 4 8103 14007 = true := by decide +kernel
theorem part_njki : scan (.fork initial deck) 14 f_njki 4 9103 14008 = true := by decide +kernel
theorem part_njkkb : scan (.fork initial deck) 13 f_njkkb 5 21103 140101 = true := by decide +kernel
theorem part_njkkd : scan (.fork initial deck) 13 f_njkkd 5 41103 140103 = true := by decide +kernel
theorem part_njkkg : scan (.fork initial deck) 13 f_njkkg 5 71103 140106 = true := by decide +kernel
theorem part_njkkh : scan (.fork initial deck) 13 f_njkkh 5 81103 140107 = true := by decide +kernel
theorem part_njkkj : scan (.fork initial deck) 13 f_njkkj 5 101103 140109 = true := by decide +kernel
theorem part_njkkq : scan (.fork initial deck) 13 f_njkkq 5 171103 140116 = true := by decide +kernel
theorem part_njkk : scan (.fork initial deck) 14 f_njkk 4 11103 14010 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkkb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkkd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkkg
  · apply takeCell
    · decide +kernel
    · exact part_njkkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkkq
  · decide +kernel
  · decide +kernel

theorem part_njk : scan (.fork initial deck) 15 f_njk 3 1103 1400 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkb
  · apply takeCell
    · decide +kernel
    · exact part_njkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njke
  · apply takeCell
    · decide +kernel
    · exact part_njkf
  · apply takeCell
    · decide +kernel
    · exact part_njkg
  · apply takeCell
    · decide +kernel
    · exact part_njkh
  · apply takeCell
    · decide +kernel
    · exact part_njki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_njl : scan (.fork initial deck) 15 f_njl 3 1203 1401 = true := by decide +kernel
theorem part_njn : scan (.fork initial deck) 15 f_njn 3 1403 1403 = true := by decide +kernel
theorem part_njoc : scan (.fork initial deck) 14 f_njoc 4 3503 14042 = true := by decide +kernel
theorem part_njod : scan (.fork initial deck) 14 f_njod 4 4503 14043 = true := by decide +kernel
theorem part_njoe : scan (.fork initial deck) 14 f_njoe 4 5503 14044 = true := by decide +kernel
theorem part_njof : scan (.fork initial deck) 14 f_njof 4 6503 14045 = true := by decide +kernel
theorem part_njog : scan (.fork initial deck) 14 f_njog 4 7503 14046 = true := by decide +kernel
theorem part_njoj : scan (.fork initial deck) 14 f_njoj 4 10503 14049 = true := by decide +kernel
theorem part_njok : scan (.fork initial deck) 14 f_njok 4 11503 14050 = true := by decide +kernel
theorem part_njom : scan (.fork initial deck) 14 f_njom 4 13503 14052 = true := by decide +kernel
theorem part_njon : scan (.fork initial deck) 14 f_njon 4 14503 14053 = true := by decide +kernel
theorem part_njoo : scan (.fork initial deck) 14 f_njoo 4 15503 14054 = true := by decide +kernel
theorem part_njos : scan (.fork initial deck) 14 f_njos 4 19503 14058 = true := by decide +kernel
theorem part_njo : scan (.fork initial deck) 15 f_njo 3 1503 1404 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njoc
  · apply takeCell
    · decide +kernel
    · exact part_njod
  · apply takeCell
    · decide +kernel
    · exact part_njoe
  · apply takeCell
    · decide +kernel
    · exact part_njof
  · apply takeCell
    · decide +kernel
    · exact part_njog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njoj
  · apply takeCell
    · decide +kernel
    · exact part_njok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njom
  · apply takeCell
    · decide +kernel
    · exact part_njon
  · apply takeCell
    · decide +kernel
    · exact part_njoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njos

theorem part_njp : scan (.fork initial deck) 15 f_njp 3 1603 1405 = true := by decide +kernel
theorem part_njqb : scan (.fork initial deck) 14 f_njqb 4 2703 14061 = true := by decide +kernel
theorem part_njqc : scan (.fork initial deck) 14 f_njqc 4 3703 14062 = true := by decide +kernel
theorem part_njqk : scan (.fork initial deck) 14 f_njqk 4 11703 14070 = true := by decide +kernel
theorem part_njqn : scan (.fork initial deck) 14 f_njqn 4 14703 14073 = true := by decide +kernel
theorem part_njqq : scan (.fork initial deck) 14 f_njqq 4 17703 14076 = true := by decide +kernel
theorem part_njqs : scan (.fork initial deck) 14 f_njqs 4 19703 14078 = true := by decide +kernel
theorem part_njq : scan (.fork initial deck) 15 f_njq 3 1703 1406 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njqb
  · apply takeCell
    · decide +kernel
    · exact part_njqc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njqk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njqn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njqs

theorem part_njrb : scan (.fork initial deck) 14 f_njrb 4 2803 14071 = true := by decide +kernel
theorem part_njrh : scan (.fork initial deck) 14 f_njrh 4 8803 14077 = true := by decide +kernel
theorem part_njri : scan (.fork initial deck) 14 f_njri 4 9803 14078 = true := by decide +kernel
theorem part_njrj : scan (.fork initial deck) 14 f_njrj 4 10803 14079 = true := by decide +kernel
theorem part_njrq : scan (.fork initial deck) 14 f_njrq 4 17803 14086 = true := by decide +kernel
theorem part_njrs : scan (.fork initial deck) 14 f_njrs 4 19803 14088 = true := by decide +kernel
theorem part_njr : scan (.fork initial deck) 15 f_njr 3 1803 1407 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njrb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njrh
  · apply takeCell
    · decide +kernel
    · exact part_njri
  · apply takeCell
    · decide +kernel
    · exact part_njrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njrq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njrs

theorem part_njsb : scan (.fork initial deck) 14 f_njsb 4 2903 14081 = true := by decide +kernel
theorem part_njsc : scan (.fork initial deck) 14 f_njsc 4 3903 14082 = true := by decide +kernel
theorem part_njsd : scan (.fork initial deck) 14 f_njsd 4 4903 14083 = true := by decide +kernel
theorem part_njsj : scan (.fork initial deck) 14 f_njsj 4 10903 14089 = true := by decide +kernel
theorem part_njsk : scan (.fork initial deck) 14 f_njsk 4 11903 14090 = true := by decide +kernel
theorem part_njsn : scan (.fork initial deck) 14 f_njsn 4 14903 14093 = true := by decide +kernel
theorem part_njso : scan (.fork initial deck) 14 f_njso 4 15903 14094 = true := by decide +kernel
theorem part_njss : scan (.fork initial deck) 14 f_njss 4 19903 14098 = true := by decide +kernel
theorem part_njs : scan (.fork initial deck) 15 f_njs 3 1903 1408 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njsb
  · apply takeCell
    · decide +kernel
    · exact part_njsc
  · apply takeCell
    · decide +kernel
    · exact part_njsd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njsj
  · apply takeCell
    · decide +kernel
    · exact part_njsk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njsn
  · apply takeCell
    · decide +kernel
    · exact part_njso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njss

theorem part_nj : scan (.fork initial deck) 16 f_nj 2 103 139 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njf
  · apply takeCell
    · decide +kernel
    · exact part_njg
  · apply takeCell
    · decide +kernel
    · exact part_njh
  · apply takeCell
    · decide +kernel
    · exact part_nji
  · apply takeCell
    · decide +kernel
    · exact part_njj
  · apply takeCell
    · decide +kernel
    · exact part_njk
  · apply takeCell
    · decide +kernel
    · exact part_njl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_njn
  · apply takeCell
    · decide +kernel
    · exact part_njo
  · apply takeCell
    · decide +kernel
    · exact part_njp
  · apply takeCell
    · decide +kernel
    · exact part_njq
  · apply takeCell
    · decide +kernel
    · exact part_njr
  · apply takeCell
    · decide +kernel
    · exact part_njs

theorem part_nkc : scan (.fork initial deck) 15 f_nkc 3 313 1402 = true := by decide +kernel
theorem part_nkd : scan (.fork initial deck) 15 f_nkd 3 413 1403 = true := by decide +kernel
theorem part_nke : scan (.fork initial deck) 15 f_nke 3 513 1404 = true := by decide +kernel
theorem part_nkg : scan (.fork initial deck) 15 f_nkg 3 713 1406 = true := by decide +kernel
theorem part_nkh : scan (.fork initial deck) 15 f_nkh 3 813 1407 = true := by decide +kernel
theorem part_nki : scan (.fork initial deck) 15 f_nki 3 913 1408 = true := by decide +kernel
theorem part_nkj : scan (.fork initial deck) 15 f_nkj 3 1013 1409 = true := by decide +kernel
theorem part_nkk : scan (.fork initial deck) 15 f_nkk 3 1113 1410 = true := by decide +kernel
theorem part_nkl : scan (.fork initial deck) 15 f_nkl 3 1213 1411 = true := by decide +kernel
theorem part_nkm : scan (.fork initial deck) 15 f_nkm 3 1313 1412 = true := by decide +kernel
theorem part_nkq : scan (.fork initial deck) 15 f_nkq 3 1713 1416 = true := by decide +kernel
theorem part_nk : scan (.fork initial deck) 16 f_nk 2 113 140 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nkc
  · apply takeCell
    · decide +kernel
    · exact part_nkd
  · apply takeCell
    · decide +kernel
    · exact part_nke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nkg
  · apply takeCell
    · decide +kernel
    · exact part_nkh
  · apply takeCell
    · decide +kernel
    · exact part_nki
  · apply takeCell
    · decide +kernel
    · exact part_nkj
  · apply takeCell
    · decide +kernel
    · exact part_nkk
  · apply takeCell
    · decide +kernel
    · exact part_nkl
  · apply takeCell
    · decide +kernel
    · exact part_nkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nkq
  · decide +kernel
  · decide +kernel

theorem part_nl : scan (.fork initial deck) 16 f_nl 2 123 141 = true := by decide +kernel
theorem part_nm : scan (.fork initial deck) 16 f_nm 2 133 142 = true := by decide +kernel
theorem part_nng : scan (.fork initial deck) 15 f_nng 3 743 1436 = true := by decide +kernel
theorem part_nnj : scan (.fork initial deck) 15 f_nnj 3 1043 1439 = true := by decide +kernel
theorem part_nnk : scan (.fork initial deck) 15 f_nnk 3 1143 1440 = true := by decide +kernel
theorem part_nnl : scan (.fork initial deck) 15 f_nnl 3 1243 1441 = true := by decide +kernel
theorem part_nns : scan (.fork initial deck) 15 f_nns 3 1943 1448 = true := by decide +kernel
theorem part_nn : scan (.fork initial deck) 16 f_nn 2 143 143 = true := by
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
    · exact part_nng
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nnj
  · apply takeCell
    · decide +kernel
    · exact part_nnk
  · apply takeCell
    · decide +kernel
    · exact part_nnl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nns

theorem part_nog : scan (.fork initial deck) 15 f_nog 3 753 1446 = true := by decide +kernel
theorem part_noh : scan (.fork initial deck) 15 f_noh 3 853 1447 = true := by decide +kernel
theorem part_noi : scan (.fork initial deck) 15 f_noi 3 953 1448 = true := by decide +kernel
theorem part_noj : scan (.fork initial deck) 15 f_noj 3 1053 1449 = true := by decide +kernel
theorem part_nol : scan (.fork initial deck) 15 f_nol 3 1253 1451 = true := by decide +kernel
theorem part_noo : scan (.fork initial deck) 15 f_noo 3 1553 1454 = true := by decide +kernel
theorem part_nop : scan (.fork initial deck) 15 f_nop 3 1653 1455 = true := by decide +kernel
theorem part_noq : scan (.fork initial deck) 15 f_noq 3 1753 1456 = true := by decide +kernel
theorem part_no : scan (.fork initial deck) 16 f_no 2 153 144 = true := by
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
    · exact part_nog
  · apply takeCell
    · decide +kernel
    · exact part_noh
  · apply takeCell
    · decide +kernel
    · exact part_noi
  · apply takeCell
    · decide +kernel
    · exact part_noj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nol
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_noo
  · apply takeCell
    · decide +kernel
    · exact part_nop
  · apply takeCell
    · decide +kernel
    · exact part_noq
  · decide +kernel
  · decide +kernel

theorem part_npa : scan (.fork initial deck) 15 f_npa 3 163 1450 = true := by decide +kernel
theorem part_npb : scan (.fork initial deck) 15 f_npb 3 263 1451 = true := by decide +kernel
theorem part_np : scan (.fork initial deck) 16 f_np 2 163 145 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_npa
  · apply takeCell
    · decide +kernel
    · exact part_npb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nqcb : scan (.fork initial deck) 14 f_nqcb 4 1373 14621 = true := by decide +kernel
theorem part_nqci : scan (.fork initial deck) 14 f_nqci 4 8373 14628 = true := by decide +kernel
theorem part_nqcj : scan (.fork initial deck) 14 f_nqcj 4 9373 14629 = true := by decide +kernel
theorem part_nqcm : scan (.fork initial deck) 14 f_nqcm 4 12373 14632 = true := by decide +kernel
theorem part_nqcn : scan (.fork initial deck) 14 f_nqcn 4 13373 14633 = true := by decide +kernel
theorem part_nqcq : scan (.fork initial deck) 14 f_nqcq 4 16373 14636 = true := by decide +kernel
theorem part_nqcr : scan (.fork initial deck) 14 f_nqcr 4 17373 14637 = true := by decide +kernel
theorem part_nqc : scan (.fork initial deck) 15 f_nqc 3 373 1462 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqcb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqci
  · apply takeCell
    · decide +kernel
    · exact part_nqcj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqcm
  · apply takeCell
    · decide +kernel
    · exact part_nqcn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqcq
  · apply takeCell
    · decide +kernel
    · exact part_nqcr
  · decide +kernel

theorem part_nqd : scan (.fork initial deck) 15 f_nqd 3 473 1463 = true := by decide +kernel
theorem part_nqee : scan (.fork initial deck) 14 f_nqee 4 4573 14644 = true := by decide +kernel
theorem part_nqej : scan (.fork initial deck) 14 f_nqej 4 9573 14649 = true := by decide +kernel
theorem part_nqen : scan (.fork initial deck) 14 f_nqen 4 13573 14653 = true := by decide +kernel
theorem part_nqe : scan (.fork initial deck) 15 f_nqe 3 573 1464 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqen
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_nqf : scan (.fork initial deck) 15 f_nqf 3 673 1465 = true := by decide +kernel
theorem part_nqg : scan (.fork initial deck) 15 f_nqg 3 773 1466 = true := by decide +kernel
theorem part_nqj : scan (.fork initial deck) 15 f_nqj 3 1073 1469 = true := by decide +kernel
theorem part_nqk : scan (.fork initial deck) 15 f_nqk 3 1173 1470 = true := by decide +kernel
theorem part_nql : scan (.fork initial deck) 15 f_nql 3 1273 1471 = true := by decide +kernel
theorem part_nqm : scan (.fork initial deck) 15 f_nqm 3 1373 1472 = true := by decide +kernel
theorem part_nqna : scan (.fork initial deck) 14 f_nqna 4 1473 14730 = true := by decide +kernel
theorem part_nqnb : scan (.fork initial deck) 14 f_nqnb 4 2473 14731 = true := by decide +kernel
theorem part_nqnc : scan (.fork initial deck) 14 f_nqnc 4 3473 14732 = true := by decide +kernel
theorem part_nqni : scan (.fork initial deck) 14 f_nqni 4 9473 14738 = true := by decide +kernel
theorem part_nqnj : scan (.fork initial deck) 14 f_nqnj 4 10473 14739 = true := by decide +kernel
theorem part_nqnq : scan (.fork initial deck) 14 f_nqnq 4 17473 14746 = true := by decide +kernel
theorem part_nqnr : scan (.fork initial deck) 14 f_nqnr 4 18473 14747 = true := by decide +kernel
theorem part_nqn : scan (.fork initial deck) 15 f_nqn 3 1473 1473 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nqna
  · apply takeCell
    · decide +kernel
    · exact part_nqnb
  · apply takeCell
    · decide +kernel
    · exact part_nqnc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqni
  · apply takeCell
    · decide +kernel
    · exact part_nqnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqnq
  · apply takeCell
    · decide +kernel
    · exact part_nqnr
  · decide +kernel

theorem part_nqo : scan (.fork initial deck) 15 f_nqo 3 1573 1474 = true := by decide +kernel
theorem part_nqs : scan (.fork initial deck) 15 f_nqs 3 1973 1478 = true := by decide +kernel
theorem part_nq : scan (.fork initial deck) 16 f_nq 2 173 146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqc
  · apply takeCell
    · decide +kernel
    · exact part_nqd
  · apply takeCell
    · decide +kernel
    · exact part_nqe
  · apply takeCell
    · decide +kernel
    · exact part_nqf
  · apply takeCell
    · decide +kernel
    · exact part_nqg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqj
  · apply takeCell
    · decide +kernel
    · exact part_nqk
  · apply takeCell
    · decide +kernel
    · exact part_nql
  · apply takeCell
    · decide +kernel
    · exact part_nqm
  · apply takeCell
    · decide +kernel
    · exact part_nqn
  · apply takeCell
    · decide +kernel
    · exact part_nqo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nqs

theorem part_nra : scan (.fork initial deck) 15 f_nra 3 183 1470 = true := by decide +kernel
theorem part_nrbj : scan (.fork initial deck) 14 f_nrbj 4 9283 14719 = true := by decide +kernel
theorem part_nrbr : scan (.fork initial deck) 14 f_nrbr 4 17283 14727 = true := by decide +kernel
theorem part_nrbs : scan (.fork initial deck) 14 f_nrbs 4 18283 14728 = true := by decide +kernel
theorem part_nrb : scan (.fork initial deck) 15 f_nrb 3 283 1471 = true := by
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
    · exact part_nrbj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nrbr
  · apply takeCell
    · decide +kernel
    · exact part_nrbs

theorem part_nrc : scan (.fork initial deck) 15 f_nrc 3 383 1472 = true := by decide +kernel
theorem part_nrd : scan (.fork initial deck) 15 f_nrd 3 483 1473 = true := by decide +kernel
theorem part_nre : scan (.fork initial deck) 15 f_nre 3 583 1474 = true := by decide +kernel
theorem part_nrf : scan (.fork initial deck) 15 f_nrf 3 683 1475 = true := by decide +kernel
theorem part_nrh : scan (.fork initial deck) 15 f_nrh 3 883 1477 = true := by decide +kernel
theorem part_nrj : scan (.fork initial deck) 15 f_nrj 3 1083 1479 = true := by decide +kernel
theorem part_nrk : scan (.fork initial deck) 15 f_nrk 3 1183 1480 = true := by decide +kernel
theorem part_nrn : scan (.fork initial deck) 15 f_nrn 3 1483 1483 = true := by decide +kernel
theorem part_nro : scan (.fork initial deck) 15 f_nro 3 1583 1484 = true := by decide +kernel
theorem part_nrp : scan (.fork initial deck) 15 f_nrp 3 1683 1485 = true := by decide +kernel
theorem part_nrq : scan (.fork initial deck) 15 f_nrq 3 1783 1486 = true := by decide +kernel
theorem part_nrr : scan (.fork initial deck) 15 f_nrr 3 1883 1487 = true := by decide +kernel
theorem part_nrs : scan (.fork initial deck) 15 f_nrs 3 1983 1488 = true := by decide +kernel
theorem part_nr : scan (.fork initial deck) 16 f_nr 2 183 147 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_nra
  · apply takeCell
    · decide +kernel
    · exact part_nrb
  · apply takeCell
    · decide +kernel
    · exact part_nrc
  · apply takeCell
    · decide +kernel
    · exact part_nrd
  · apply takeCell
    · decide +kernel
    · exact part_nre
  · apply takeCell
    · decide +kernel
    · exact part_nrf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nrh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nrj
  · apply takeCell
    · decide +kernel
    · exact part_nrk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_nrn
  · apply takeCell
    · decide +kernel
    · exact part_nro
  · apply takeCell
    · decide +kernel
    · exact part_nrp
  · apply takeCell
    · decide +kernel
    · exact part_nrq
  · apply takeCell
    · decide +kernel
    · exact part_nrr
  · apply takeCell
    · decide +kernel
    · exact part_nrs

theorem part_n : scan (.fork initial deck) 17 f_n 1 13 13 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_na
  · apply takeCell
    · decide +kernel
    · exact part_nb
  · apply takeCell
    · decide +kernel
    · exact part_nc
  · apply takeCell
    · decide +kernel
    · exact part_nd
  · apply takeCell
    · decide +kernel
    · exact part_ne
  · apply takeCell
    · decide +kernel
    · exact part_nf
  · apply takeCell
    · decide +kernel
    · exact part_ng
  · apply takeCell
    · decide +kernel
    · exact part_nh
  · apply takeCell
    · decide +kernel
    · exact part_ni
  · apply takeCell
    · decide +kernel
    · exact part_nj
  · apply takeCell
    · decide +kernel
    · exact part_nk
  · apply takeCell
    · decide +kernel
    · exact part_nl
  · apply takeCell
    · decide +kernel
    · exact part_nm
  · apply takeCell
    · decide +kernel
    · exact part_nn
  · apply takeCell
    · decide +kernel
    · exact part_no
  · apply takeCell
    · decide +kernel
    · exact part_np
  · apply takeCell
    · decide +kernel
    · exact part_nq
  · apply takeCell
    · decide +kernel
    · exact part_nr
  · decide +kernel

end FourPhase.Prefix.Peaks
