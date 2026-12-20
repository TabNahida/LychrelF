import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_maa : scan (.fork initial deck) 15 f_maa 3 12 1200 = true := by decide +kernel
theorem part_mab : scan (.fork initial deck) 15 f_mab 3 112 1201 = true := by decide +kernel
theorem part_mac : scan (.fork initial deck) 15 f_mac 3 212 1202 = true := by decide +kernel
theorem part_mae : scan (.fork initial deck) 15 f_mae 3 412 1204 = true := by decide +kernel
theorem part_maf : scan (.fork initial deck) 15 f_maf 3 512 1205 = true := by decide +kernel
theorem part_mai : scan (.fork initial deck) 15 f_mai 3 812 1208 = true := by decide +kernel
theorem part_mak : scan (.fork initial deck) 15 f_mak 3 1012 1210 = true := by decide +kernel
theorem part_mam : scan (.fork initial deck) 15 f_mam 3 1212 1212 = true := by decide +kernel
theorem part_man : scan (.fork initial deck) 15 f_man 3 1312 1213 = true := by decide +kernel
theorem part_maq : scan (.fork initial deck) 15 f_maq 3 1612 1216 = true := by decide +kernel
theorem part_ma : scan (.fork initial deck) 16 f_ma 2 12 120 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_maa
  · apply takeCell
    · decide +kernel
    · exact part_mab
  · apply takeCell
    · decide +kernel
    · exact part_mac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mae
  · apply takeCell
    · decide +kernel
    · exact part_maf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mam
  · apply takeCell
    · decide +kernel
    · exact part_man
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_maq
  · decide +kernel
  · decide +kernel

theorem part_mba : scan (.fork initial deck) 15 f_mba 3 22 1210 = true := by decide +kernel
theorem part_mbb : scan (.fork initial deck) 15 f_mbb 3 122 1211 = true := by decide +kernel
theorem part_mbi : scan (.fork initial deck) 15 f_mbi 3 822 1218 = true := by decide +kernel
theorem part_mbj : scan (.fork initial deck) 15 f_mbj 3 922 1219 = true := by decide +kernel
theorem part_mbm : scan (.fork initial deck) 15 f_mbm 3 1222 1222 = true := by decide +kernel
theorem part_mbq : scan (.fork initial deck) 15 f_mbq 3 1622 1226 = true := by decide +kernel
theorem part_mbr : scan (.fork initial deck) 15 f_mbr 3 1722 1227 = true := by decide +kernel
theorem part_mb : scan (.fork initial deck) 16 f_mb 2 22 121 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mba
  · apply takeCell
    · decide +kernel
    · exact part_mbb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mbi
  · apply takeCell
    · decide +kernel
    · exact part_mbj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mbm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mbq
  · apply takeCell
    · decide +kernel
    · exact part_mbr
  · decide +kernel

theorem part_mc : scan (.fork initial deck) 16 f_mc 2 32 122 = true := by decide +kernel
theorem part_md : scan (.fork initial deck) 16 f_md 2 42 123 = true := by decide +kernel
theorem part_mea : scan (.fork initial deck) 15 f_mea 3 52 1240 = true := by decide +kernel
theorem part_meb : scan (.fork initial deck) 15 f_meb 3 152 1241 = true := by decide +kernel
theorem part_mee : scan (.fork initial deck) 15 f_mee 3 452 1244 = true := by decide +kernel
theorem part_mefa : scan (.fork initial deck) 14 f_mefa 4 552 12450 = true := by decide +kernel
theorem part_mefb : scan (.fork initial deck) 14 f_mefb 4 1552 12451 = true := by decide +kernel
theorem part_mefd : scan (.fork initial deck) 14 f_mefd 4 3552 12453 = true := by decide +kernel
theorem part_mefe : scan (.fork initial deck) 14 f_mefe 4 4552 12454 = true := by decide +kernel
theorem part_mefi : scan (.fork initial deck) 14 f_mefi 4 8552 12458 = true := by decide +kernel
theorem part_mefj : scan (.fork initial deck) 14 f_mefj 4 9552 12459 = true := by decide +kernel
theorem part_mefl : scan (.fork initial deck) 14 f_mefl 4 11552 12461 = true := by decide +kernel
theorem part_mefm : scan (.fork initial deck) 14 f_mefm 4 12552 12462 = true := by decide +kernel
theorem part_mefn : scan (.fork initial deck) 14 f_mefn 4 13552 12463 = true := by decide +kernel
theorem part_mefr : scan (.fork initial deck) 14 f_mefr 4 17552 12467 = true := by decide +kernel
theorem part_mef : scan (.fork initial deck) 15 f_mef 3 552 1245 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mefa
  · apply takeCell
    · decide +kernel
    · exact part_mefb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mefd
  · apply takeCell
    · decide +kernel
    · exact part_mefe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mefi
  · apply takeCell
    · decide +kernel
    · exact part_mefj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mefl
  · apply takeCell
    · decide +kernel
    · exact part_mefm
  · apply takeCell
    · decide +kernel
    · exact part_mefn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mefr
  · decide +kernel

theorem part_meg : scan (.fork initial deck) 15 f_meg 3 652 1246 = true := by decide +kernel
theorem part_meh : scan (.fork initial deck) 15 f_meh 3 752 1247 = true := by decide +kernel
theorem part_mei : scan (.fork initial deck) 15 f_mei 3 852 1248 = true := by decide +kernel
theorem part_mek : scan (.fork initial deck) 15 f_mek 3 1052 1250 = true := by decide +kernel
theorem part_mem : scan (.fork initial deck) 15 f_mem 3 1252 1252 = true := by decide +kernel
theorem part_mena : scan (.fork initial deck) 14 f_mena 4 1352 12530 = true := by decide +kernel
theorem part_menb : scan (.fork initial deck) 14 f_menb 4 2352 12531 = true := by decide +kernel
theorem part_mene : scan (.fork initial deck) 14 f_mene 4 5352 12534 = true := by decide +kernel
theorem part_menj : scan (.fork initial deck) 14 f_menj 4 10352 12539 = true := by decide +kernel
theorem part_menl : scan (.fork initial deck) 14 f_menl 4 12352 12541 = true := by decide +kernel
theorem part_menm : scan (.fork initial deck) 14 f_menm 4 13352 12542 = true := by decide +kernel
theorem part_men : scan (.fork initial deck) 15 f_men 3 1352 1253 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mena
  · apply takeCell
    · decide +kernel
    · exact part_menb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mene
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_menj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_menl
  · apply takeCell
    · decide +kernel
    · exact part_menm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_meo : scan (.fork initial deck) 15 f_meo 3 1452 1254 = true := by decide +kernel
theorem part_meq : scan (.fork initial deck) 15 f_meq 3 1652 1256 = true := by decide +kernel
theorem part_me : scan (.fork initial deck) 16 f_me 2 52 124 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mea
  · apply takeCell
    · decide +kernel
    · exact part_meb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mee
  · apply takeCell
    · decide +kernel
    · exact part_mef
  · apply takeCell
    · decide +kernel
    · exact part_meg
  · apply takeCell
    · decide +kernel
    · exact part_meh
  · apply takeCell
    · decide +kernel
    · exact part_mei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mem
  · apply takeCell
    · decide +kernel
    · exact part_men
  · apply takeCell
    · decide +kernel
    · exact part_meo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_meq
  · decide +kernel
  · decide +kernel

theorem part_mf : scan (.fork initial deck) 16 f_mf 2 62 125 = true := by decide +kernel
theorem part_mga : scan (.fork initial deck) 15 f_mga 3 72 1260 = true := by decide +kernel
theorem part_mgb : scan (.fork initial deck) 15 f_mgb 3 172 1261 = true := by decide +kernel
theorem part_mgc : scan (.fork initial deck) 15 f_mgc 3 272 1262 = true := by decide +kernel
theorem part_mge : scan (.fork initial deck) 15 f_mge 3 472 1264 = true := by decide +kernel
theorem part_mgg : scan (.fork initial deck) 15 f_mgg 3 672 1266 = true := by decide +kernel
theorem part_mghd : scan (.fork initial deck) 14 f_mghd 4 3772 12673 = true := by decide +kernel
theorem part_mghl : scan (.fork initial deck) 14 f_mghl 4 11772 12681 = true := by decide +kernel
theorem part_mghm : scan (.fork initial deck) 14 f_mghm 4 12772 12682 = true := by decide +kernel
theorem part_mgh : scan (.fork initial deck) 15 f_mgh 3 772 1267 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mghd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mghl
  · apply takeCell
    · decide +kernel
    · exact part_mghm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mgi : scan (.fork initial deck) 15 f_mgi 3 872 1268 = true := by decide +kernel
theorem part_mgj : scan (.fork initial deck) 15 f_mgj 3 972 1269 = true := by decide +kernel
theorem part_mgk : scan (.fork initial deck) 15 f_mgk 3 1072 1270 = true := by decide +kernel
theorem part_mgo : scan (.fork initial deck) 15 f_mgo 3 1472 1274 = true := by decide +kernel
theorem part_mgp : scan (.fork initial deck) 15 f_mgp 3 1572 1275 = true := by decide +kernel
theorem part_mgq : scan (.fork initial deck) 15 f_mgq 3 1672 1276 = true := by decide +kernel
theorem part_mgs : scan (.fork initial deck) 15 f_mgs 3 1872 1278 = true := by decide +kernel
theorem part_mg : scan (.fork initial deck) 16 f_mg 2 72 126 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mga
  · apply takeCell
    · decide +kernel
    · exact part_mgb
  · apply takeCell
    · decide +kernel
    · exact part_mgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mgg
  · apply takeCell
    · decide +kernel
    · exact part_mgh
  · apply takeCell
    · decide +kernel
    · exact part_mgi
  · apply takeCell
    · decide +kernel
    · exact part_mgj
  · apply takeCell
    · decide +kernel
    · exact part_mgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mgo
  · apply takeCell
    · decide +kernel
    · exact part_mgp
  · apply takeCell
    · decide +kernel
    · exact part_mgq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mgs

theorem part_mhc : scan (.fork initial deck) 15 f_mhc 3 282 1272 = true := by decide +kernel
theorem part_mhd : scan (.fork initial deck) 15 f_mhd 3 382 1273 = true := by decide +kernel
theorem part_mhe : scan (.fork initial deck) 15 f_mhe 3 482 1274 = true := by decide +kernel
theorem part_mhf : scan (.fork initial deck) 15 f_mhf 3 582 1275 = true := by decide +kernel
theorem part_mhg : scan (.fork initial deck) 15 f_mhg 3 682 1276 = true := by decide +kernel
theorem part_mhh : scan (.fork initial deck) 15 f_mhh 3 782 1277 = true := by decide +kernel
theorem part_mhi : scan (.fork initial deck) 15 f_mhi 3 882 1278 = true := by decide +kernel
theorem part_mhj : scan (.fork initial deck) 15 f_mhj 3 982 1279 = true := by decide +kernel
theorem part_mhk : scan (.fork initial deck) 15 f_mhk 3 1082 1280 = true := by decide +kernel
theorem part_mhmh : scan (.fork initial deck) 14 f_mhmh 4 8282 12827 = true := by decide +kernel
theorem part_mhmi : scan (.fork initial deck) 14 f_mhmi 4 9282 12828 = true := by decide +kernel
theorem part_mhmj : scan (.fork initial deck) 14 f_mhmj 4 10282 12829 = true := by decide +kernel
theorem part_mhmk : scan (.fork initial deck) 14 f_mhmk 4 11282 12830 = true := by decide +kernel
theorem part_mhml : scan (.fork initial deck) 14 f_mhml 4 12282 12831 = true := by decide +kernel
theorem part_mhmp : scan (.fork initial deck) 14 f_mhmp 4 16282 12835 = true := by decide +kernel
theorem part_mhmq : scan (.fork initial deck) 14 f_mhmq 4 17282 12836 = true := by decide +kernel
theorem part_mhmr : scan (.fork initial deck) 14 f_mhmr 4 18282 12837 = true := by decide +kernel
theorem part_mhms : scan (.fork initial deck) 14 f_mhms 4 19282 12838 = true := by decide +kernel
theorem part_mhm : scan (.fork initial deck) 15 f_mhm 3 1282 1282 = true := by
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
    · exact part_mhmh
  · apply takeCell
    · decide +kernel
    · exact part_mhmi
  · apply takeCell
    · decide +kernel
    · exact part_mhmj
  · apply takeCell
    · decide +kernel
    · exact part_mhmk
  · apply takeCell
    · decide +kernel
    · exact part_mhml
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mhmp
  · apply takeCell
    · decide +kernel
    · exact part_mhmq
  · apply takeCell
    · decide +kernel
    · exact part_mhmr
  · apply takeCell
    · decide +kernel
    · exact part_mhms

theorem part_mhn : scan (.fork initial deck) 15 f_mhn 3 1382 1283 = true := by decide +kernel
theorem part_mho : scan (.fork initial deck) 15 f_mho 3 1482 1284 = true := by decide +kernel
theorem part_mhpi : scan (.fork initial deck) 14 f_mhpi 4 9582 12858 = true := by decide +kernel
theorem part_mhpm : scan (.fork initial deck) 14 f_mhpm 4 13582 12862 = true := by decide +kernel
theorem part_mhpo : scan (.fork initial deck) 14 f_mhpo 4 15582 12864 = true := by decide +kernel
theorem part_mhpp : scan (.fork initial deck) 14 f_mhpp 4 16582 12865 = true := by decide +kernel
theorem part_mhpq : scan (.fork initial deck) 14 f_mhpq 4 17582 12866 = true := by decide +kernel
theorem part_mhpr : scan (.fork initial deck) 14 f_mhpr 4 18582 12867 = true := by decide +kernel
theorem part_mhp : scan (.fork initial deck) 15 f_mhp 3 1582 1285 = true := by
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
    · exact part_mhpi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mhpm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mhpo
  · apply takeCell
    · decide +kernel
    · exact part_mhpp
  · apply takeCell
    · decide +kernel
    · exact part_mhpq
  · apply takeCell
    · decide +kernel
    · exact part_mhpr
  · decide +kernel

theorem part_mh : scan (.fork initial deck) 16 f_mh 2 82 127 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mhc
  · apply takeCell
    · decide +kernel
    · exact part_mhd
  · apply takeCell
    · decide +kernel
    · exact part_mhe
  · apply takeCell
    · decide +kernel
    · exact part_mhf
  · apply takeCell
    · decide +kernel
    · exact part_mhg
  · apply takeCell
    · decide +kernel
    · exact part_mhh
  · apply takeCell
    · decide +kernel
    · exact part_mhi
  · apply takeCell
    · decide +kernel
    · exact part_mhj
  · apply takeCell
    · decide +kernel
    · exact part_mhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mhm
  · apply takeCell
    · decide +kernel
    · exact part_mhn
  · apply takeCell
    · decide +kernel
    · exact part_mho
  · apply takeCell
    · decide +kernel
    · exact part_mhp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mia : scan (.fork initial deck) 15 f_mia 3 92 1280 = true := by decide +kernel
theorem part_mic : scan (.fork initial deck) 15 f_mic 3 292 1282 = true := by decide +kernel
theorem part_mii : scan (.fork initial deck) 15 f_mii 3 892 1288 = true := by decide +kernel
theorem part_mim : scan (.fork initial deck) 15 f_mim 3 1292 1292 = true := by decide +kernel
theorem part_mi : scan (.fork initial deck) 16 f_mi 2 92 128 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mjac : scan (.fork initial deck) 14 f_mjac 4 2102 12902 = true := by decide +kernel
theorem part_mjaj : scan (.fork initial deck) 14 f_mjaj 4 9102 12909 = true := by decide +kernel
theorem part_mjas : scan (.fork initial deck) 14 f_mjas 4 18102 12918 = true := by decide +kernel
theorem part_mja : scan (.fork initial deck) 15 f_mja 3 102 1290 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mjac
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mjaj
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
    · exact part_mjas

theorem part_mjb : scan (.fork initial deck) 15 f_mjb 3 202 1291 = true := by decide +kernel
theorem part_mje : scan (.fork initial deck) 15 f_mje 3 502 1294 = true := by decide +kernel
theorem part_mjj : scan (.fork initial deck) 15 f_mjj 3 1002 1299 = true := by decide +kernel
theorem part_mjm : scan (.fork initial deck) 15 f_mjm 3 1302 1302 = true := by decide +kernel
theorem part_mjq : scan (.fork initial deck) 15 f_mjq 3 1702 1306 = true := by decide +kernel
theorem part_mj : scan (.fork initial deck) 16 f_mj 2 102 129 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mja
  · apply takeCell
    · decide +kernel
    · exact part_mjb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mjm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mjq
  · decide +kernel
  · decide +kernel

theorem part_mka : scan (.fork initial deck) 15 f_mka 3 112 1300 = true := by decide +kernel
theorem part_mkca : scan (.fork initial deck) 14 f_mkca 4 312 13020 = true := by decide +kernel
theorem part_mkcc : scan (.fork initial deck) 14 f_mkcc 4 2312 13022 = true := by decide +kernel
theorem part_mkck : scan (.fork initial deck) 14 f_mkck 4 10312 13030 = true := by decide +kernel
theorem part_mkc : scan (.fork initial deck) 15 f_mkc 3 312 1302 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mkca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mkcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mkck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mke : scan (.fork initial deck) 15 f_mke 3 512 1304 = true := by decide +kernel
theorem part_mki : scan (.fork initial deck) 15 f_mki 3 912 1308 = true := by decide +kernel
theorem part_mkk : scan (.fork initial deck) 15 f_mkk 3 1112 1310 = true := by decide +kernel
theorem part_mkm : scan (.fork initial deck) 15 f_mkm 3 1312 1312 = true := by decide +kernel
theorem part_mkr : scan (.fork initial deck) 15 f_mkr 3 1812 1317 = true := by decide +kernel
theorem part_mks : scan (.fork initial deck) 15 f_mks 3 1912 1318 = true := by decide +kernel
theorem part_mk : scan (.fork initial deck) 16 f_mk 2 112 130 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mkr
  · apply takeCell
    · decide +kernel
    · exact part_mks

theorem part_mlab : scan (.fork initial deck) 14 f_mlab 4 1122 13101 = true := by decide +kernel
theorem part_mlac : scan (.fork initial deck) 14 f_mlac 4 2122 13102 = true := by decide +kernel
theorem part_mlad : scan (.fork initial deck) 14 f_mlad 4 3122 13103 = true := by decide +kernel
theorem part_mlaf : scan (.fork initial deck) 14 f_mlaf 4 5122 13105 = true := by decide +kernel
theorem part_mlaj : scan (.fork initial deck) 14 f_mlaj 4 9122 13109 = true := by decide +kernel
theorem part_mlak : scan (.fork initial deck) 14 f_mlak 4 10122 13110 = true := by decide +kernel
theorem part_mlam : scan (.fork initial deck) 14 f_mlam 4 12122 13112 = true := by decide +kernel
theorem part_mlap : scan (.fork initial deck) 14 f_mlap 4 15122 13115 = true := by decide +kernel
theorem part_mla : scan (.fork initial deck) 15 f_mla 3 122 1310 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlab
  · apply takeCell
    · decide +kernel
    · exact part_mlac
  · apply takeCell
    · decide +kernel
    · exact part_mlad
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlaf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlaj
  · apply takeCell
    · decide +kernel
    · exact part_mlak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlam
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlap
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mlb : scan (.fork initial deck) 15 f_mlb 3 222 1311 = true := by decide +kernel
theorem part_mlcf : scan (.fork initial deck) 14 f_mlcf 4 5322 13125 = true := by decide +kernel
theorem part_mlcg : scan (.fork initial deck) 14 f_mlcg 4 6322 13126 = true := by decide +kernel
theorem part_mlcj : scan (.fork initial deck) 14 f_mlcj 4 9322 13129 = true := by decide +kernel
theorem part_mlcl : scan (.fork initial deck) 14 f_mlcl 4 11322 13131 = true := by decide +kernel
theorem part_mlcm : scan (.fork initial deck) 14 f_mlcm 4 12322 13132 = true := by decide +kernel
theorem part_mlco : scan (.fork initial deck) 14 f_mlco 4 14322 13134 = true := by decide +kernel
theorem part_mlc : scan (.fork initial deck) 15 f_mlc 3 322 1312 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlcf
  · apply takeCell
    · decide +kernel
    · exact part_mlcg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlcj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlcl
  · apply takeCell
    · decide +kernel
    · exact part_mlcm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mlda : scan (.fork initial deck) 14 f_mlda 4 422 13130 = true := by decide +kernel
theorem part_mldb : scan (.fork initial deck) 14 f_mldb 4 1422 13131 = true := by decide +kernel
theorem part_mldc : scan (.fork initial deck) 14 f_mldc 4 2422 13132 = true := by decide +kernel
theorem part_mldd : scan (.fork initial deck) 14 f_mldd 4 3422 13133 = true := by decide +kernel
theorem part_mld : scan (.fork initial deck) 15 f_mld 3 422 1313 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mlda
  · apply takeCell
    · decide +kernel
    · exact part_mldb
  · apply takeCell
    · decide +kernel
    · exact part_mldc
  · apply takeCell
    · decide +kernel
    · exact part_mldd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mle : scan (.fork initial deck) 15 f_mle 3 522 1314 = true := by decide +kernel
theorem part_mlf : scan (.fork initial deck) 15 f_mlf 3 622 1315 = true := by decide +kernel
theorem part_mlg : scan (.fork initial deck) 15 f_mlg 3 722 1316 = true := by decide +kernel
theorem part_mlh : scan (.fork initial deck) 15 f_mlh 3 822 1317 = true := by decide +kernel
theorem part_mli : scan (.fork initial deck) 15 f_mli 3 922 1318 = true := by decide +kernel
theorem part_mlja : scan (.fork initial deck) 14 f_mlja 4 1022 13190 = true := by decide +kernel
theorem part_mljc : scan (.fork initial deck) 14 f_mljc 4 3022 13192 = true := by decide +kernel
theorem part_mljj : scan (.fork initial deck) 14 f_mljj 4 10022 13199 = true := by decide +kernel
theorem part_mljl : scan (.fork initial deck) 14 f_mljl 4 12022 13201 = true := by decide +kernel
theorem part_mlj : scan (.fork initial deck) 15 f_mlj 3 1022 1319 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mlja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mljc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mljj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mljl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mlk : scan (.fork initial deck) 15 f_mlk 3 1122 1320 = true := by decide +kernel
theorem part_mll : scan (.fork initial deck) 15 f_mll 3 1222 1321 = true := by decide +kernel
theorem part_mlmn : scan (.fork initial deck) 14 f_mlmn 4 14322 13233 = true := by decide +kernel
theorem part_mlmq : scan (.fork initial deck) 14 f_mlmq 4 17322 13236 = true := by decide +kernel
theorem part_mlmr : scan (.fork initial deck) 14 f_mlmr 4 18322 13237 = true := by decide +kernel
theorem part_mlms : scan (.fork initial deck) 14 f_mlms 4 19322 13238 = true := by decide +kernel
theorem part_mlm : scan (.fork initial deck) 15 f_mlm 3 1322 1322 = true := by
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
    · exact part_mlmn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlmq
  · apply takeCell
    · decide +kernel
    · exact part_mlmr
  · apply takeCell
    · decide +kernel
    · exact part_mlms

theorem part_mln : scan (.fork initial deck) 15 f_mln 3 1422 1323 = true := by decide +kernel
theorem part_mlpb : scan (.fork initial deck) 14 f_mlpb 4 2622 13251 = true := by decide +kernel
theorem part_mlpd : scan (.fork initial deck) 14 f_mlpd 4 4622 13253 = true := by decide +kernel
theorem part_mlpi : scan (.fork initial deck) 14 f_mlpi 4 9622 13258 = true := by decide +kernel
theorem part_mlpp : scan (.fork initial deck) 14 f_mlpp 4 16622 13265 = true := by decide +kernel
theorem part_mlp : scan (.fork initial deck) 15 f_mlp 3 1622 1325 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlpb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlpd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlpi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlpp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mlq : scan (.fork initial deck) 15 f_mlq 3 1722 1326 = true := by decide +kernel
theorem part_mlr : scan (.fork initial deck) 15 f_mlr 3 1822 1327 = true := by decide +kernel
theorem part_ml : scan (.fork initial deck) 16 f_ml 2 122 131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mla
  · apply takeCell
    · decide +kernel
    · exact part_mlb
  · apply takeCell
    · decide +kernel
    · exact part_mlc
  · apply takeCell
    · decide +kernel
    · exact part_mld
  · apply takeCell
    · decide +kernel
    · exact part_mle
  · apply takeCell
    · decide +kernel
    · exact part_mlf
  · apply takeCell
    · decide +kernel
    · exact part_mlg
  · apply takeCell
    · decide +kernel
    · exact part_mlh
  · apply takeCell
    · decide +kernel
    · exact part_mli
  · apply takeCell
    · decide +kernel
    · exact part_mlj
  · apply takeCell
    · decide +kernel
    · exact part_mlk
  · apply takeCell
    · decide +kernel
    · exact part_mll
  · apply takeCell
    · decide +kernel
    · exact part_mlm
  · apply takeCell
    · decide +kernel
    · exact part_mln
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mlp
  · apply takeCell
    · decide +kernel
    · exact part_mlq
  · apply takeCell
    · decide +kernel
    · exact part_mlr
  · decide +kernel

theorem part_mma : scan (.fork initial deck) 15 f_mma 3 132 1320 = true := by decide +kernel
theorem part_mmcc : scan (.fork initial deck) 14 f_mmcc 4 2332 13222 = true := by decide +kernel
theorem part_mmcee : scan (.fork initial deck) 13 f_mmcee 5 44332 132244 = true := by decide +kernel
theorem part_mmcei : scan (.fork initial deck) 13 f_mmcei 5 84332 132248 = true := by decide +kernel
theorem part_mmcek : scan (.fork initial deck) 13 f_mmcek 5 104332 132250 = true := by decide +kernel
theorem part_mmcem : scan (.fork initial deck) 13 f_mmcem 5 124332 132252 = true := by decide +kernel
theorem part_mmce : scan (.fork initial deck) 14 f_mmce 4 4332 13224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mmcg : scan (.fork initial deck) 14 f_mmcg 4 6332 13226 = true := by decide +kernel
theorem part_mmci : scan (.fork initial deck) 14 f_mmci 4 8332 13228 = true := by decide +kernel
theorem part_mmcm : scan (.fork initial deck) 14 f_mmcm 4 12332 13232 = true := by decide +kernel
theorem part_mmcn : scan (.fork initial deck) 14 f_mmcn 4 13332 13233 = true := by decide +kernel
theorem part_mmco : scan (.fork initial deck) 14 f_mmco 4 14332 13234 = true := by decide +kernel
theorem part_mmc : scan (.fork initial deck) 15 f_mmc 3 332 1322 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmcm
  · apply takeCell
    · decide +kernel
    · exact part_mmcn
  · apply takeCell
    · decide +kernel
    · exact part_mmco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mme : scan (.fork initial deck) 15 f_mme 3 532 1324 = true := by decide +kernel
theorem part_mmf : scan (.fork initial deck) 15 f_mmf 3 632 1325 = true := by decide +kernel
theorem part_mmgg : scan (.fork initial deck) 14 f_mmgg 4 6732 13266 = true := by decide +kernel
theorem part_mmgi : scan (.fork initial deck) 14 f_mmgi 4 8732 13268 = true := by decide +kernel
theorem part_mmgk : scan (.fork initial deck) 14 f_mmgk 4 10732 13270 = true := by decide +kernel
theorem part_mmgl : scan (.fork initial deck) 14 f_mmgl 4 11732 13271 = true := by decide +kernel
theorem part_mmgm : scan (.fork initial deck) 14 f_mmgm 4 12732 13272 = true := by decide +kernel
theorem part_mmgn : scan (.fork initial deck) 14 f_mmgn 4 13732 13273 = true := by decide +kernel
theorem part_mmgoi : scan (.fork initial deck) 13 f_mmgoi 5 94732 132748 = true := by decide +kernel
theorem part_mmgop : scan (.fork initial deck) 13 f_mmgop 5 164732 132755 = true := by decide +kernel
theorem part_mmgoq : scan (.fork initial deck) 13 f_mmgoq 5 174732 132756 = true := by decide +kernel
theorem part_mmgor : scan (.fork initial deck) 13 f_mmgor 5 184732 132757 = true := by decide +kernel
theorem part_mmgo : scan (.fork initial deck) 14 f_mmgo 4 14732 13274 = true := by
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
    · exact part_mmgoi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmgop
  · apply takeCell
    · decide +kernel
    · exact part_mmgoq
  · apply takeCell
    · decide +kernel
    · exact part_mmgor
  · decide +kernel

theorem part_mmgp : scan (.fork initial deck) 14 f_mmgp 4 15732 13275 = true := by decide +kernel
theorem part_mmgq : scan (.fork initial deck) 14 f_mmgq 4 16732 13276 = true := by decide +kernel
theorem part_mmgr : scan (.fork initial deck) 14 f_mmgr 4 17732 13277 = true := by decide +kernel
theorem part_mmgs : scan (.fork initial deck) 14 f_mmgs 4 18732 13278 = true := by decide +kernel
theorem part_mmg : scan (.fork initial deck) 15 f_mmg 3 732 1326 = true := by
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
    · exact part_mmgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmgk
  · apply takeCell
    · decide +kernel
    · exact part_mmgl
  · apply takeCell
    · decide +kernel
    · exact part_mmgm
  · apply takeCell
    · decide +kernel
    · exact part_mmgn
  · apply takeCell
    · decide +kernel
    · exact part_mmgo
  · apply takeCell
    · decide +kernel
    · exact part_mmgp
  · apply takeCell
    · decide +kernel
    · exact part_mmgq
  · apply takeCell
    · decide +kernel
    · exact part_mmgr
  · apply takeCell
    · decide +kernel
    · exact part_mmgs

theorem part_mmh : scan (.fork initial deck) 15 f_mmh 3 832 1327 = true := by decide +kernel
theorem part_mmie : scan (.fork initial deck) 14 f_mmie 4 4932 13284 = true := by decide +kernel
theorem part_mmih : scan (.fork initial deck) 14 f_mmih 4 7932 13287 = true := by decide +kernel
theorem part_mmii : scan (.fork initial deck) 14 f_mmii 4 8932 13288 = true := by decide +kernel
theorem part_mmin : scan (.fork initial deck) 14 f_mmin 4 13932 13293 = true := by decide +kernel
theorem part_mmiq : scan (.fork initial deck) 14 f_mmiq 4 16932 13296 = true := by decide +kernel
theorem part_mmi : scan (.fork initial deck) 15 f_mmi 3 932 1328 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmie
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmih
  · apply takeCell
    · decide +kernel
    · exact part_mmii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmin
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmiq
  · decide +kernel
  · decide +kernel

theorem part_mmkk : scan (.fork initial deck) 14 f_mmkk 4 11132 13310 = true := by decide +kernel
theorem part_mmkm : scan (.fork initial deck) 14 f_mmkm 4 13132 13312 = true := by decide +kernel
theorem part_mmkn : scan (.fork initial deck) 14 f_mmkn 4 14132 13313 = true := by decide +kernel
theorem part_mmko : scan (.fork initial deck) 14 f_mmko 4 15132 13314 = true := by decide +kernel
theorem part_mmkq : scan (.fork initial deck) 14 f_mmkq 4 17132 13316 = true := by decide +kernel
theorem part_mmk : scan (.fork initial deck) 15 f_mmk 3 1132 1330 = true := by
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
    · exact part_mmkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmkm
  · apply takeCell
    · decide +kernel
    · exact part_mmkn
  · apply takeCell
    · decide +kernel
    · exact part_mmko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmkq
  · decide +kernel
  · decide +kernel

theorem part_mml : scan (.fork initial deck) 15 f_mml 3 1232 1331 = true := by decide +kernel
theorem part_mmma : scan (.fork initial deck) 14 f_mmma 4 1332 13320 = true := by decide +kernel
theorem part_mmmm : scan (.fork initial deck) 14 f_mmmm 4 13332 13332 = true := by decide +kernel
theorem part_mmmo : scan (.fork initial deck) 14 f_mmmo 4 15332 13334 = true := by decide +kernel
theorem part_mmmq : scan (.fork initial deck) 14 f_mmmq 4 17332 13336 = true := by decide +kernel
theorem part_mmms : scan (.fork initial deck) 14 f_mmms 4 19332 13338 = true := by decide +kernel
theorem part_mmm : scan (.fork initial deck) 15 f_mmm 3 1332 1332 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mmma
  · decide +kernel
  · decide +kernel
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
    · exact part_mmmm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmms

theorem part_mmn : scan (.fork initial deck) 15 f_mmn 3 1432 1333 = true := by decide +kernel
theorem part_mmo : scan (.fork initial deck) 15 f_mmo 3 1532 1334 = true := by decide +kernel
theorem part_mmpa : scan (.fork initial deck) 14 f_mmpa 4 1632 13350 = true := by decide +kernel
theorem part_mmpj : scan (.fork initial deck) 14 f_mmpj 4 10632 13359 = true := by decide +kernel
theorem part_mmpl : scan (.fork initial deck) 14 f_mmpl 4 12632 13361 = true := by decide +kernel
theorem part_mmpn : scan (.fork initial deck) 14 f_mmpn 4 14632 13363 = true := by decide +kernel
theorem part_mmp : scan (.fork initial deck) 15 f_mmp 3 1632 1335 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mmpa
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
    · exact part_mmpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmpl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmpn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mmqq : scan (.fork initial deck) 14 f_mmqq 4 17732 13376 = true := by decide +kernel
theorem part_mmqr : scan (.fork initial deck) 14 f_mmqr 4 18732 13377 = true := by decide +kernel
theorem part_mmqs : scan (.fork initial deck) 14 f_mmqs 4 19732 13378 = true := by decide +kernel
theorem part_mmq : scan (.fork initial deck) 15 f_mmq 3 1732 1336 = true := by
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
    · exact part_mmqq
  · apply takeCell
    · decide +kernel
    · exact part_mmqr
  · apply takeCell
    · decide +kernel
    · exact part_mmqs

theorem part_mmr : scan (.fork initial deck) 15 f_mmr 3 1832 1337 = true := by decide +kernel
theorem part_mms : scan (.fork initial deck) 15 f_mms 3 1932 1338 = true := by decide +kernel
theorem part_mm : scan (.fork initial deck) 16 f_mm 2 132 132 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mma
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mme
  · apply takeCell
    · decide +kernel
    · exact part_mmf
  · apply takeCell
    · decide +kernel
    · exact part_mmg
  · apply takeCell
    · decide +kernel
    · exact part_mmh
  · apply takeCell
    · decide +kernel
    · exact part_mmi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mmk
  · apply takeCell
    · decide +kernel
    · exact part_mml
  · apply takeCell
    · decide +kernel
    · exact part_mmm
  · apply takeCell
    · decide +kernel
    · exact part_mmn
  · apply takeCell
    · decide +kernel
    · exact part_mmo
  · apply takeCell
    · decide +kernel
    · exact part_mmp
  · apply takeCell
    · decide +kernel
    · exact part_mmq
  · apply takeCell
    · decide +kernel
    · exact part_mmr
  · apply takeCell
    · decide +kernel
    · exact part_mms

theorem part_mna : scan (.fork initial deck) 15 f_mna 3 142 1330 = true := by decide +kernel
theorem part_mnb : scan (.fork initial deck) 15 f_mnb 3 242 1331 = true := by decide +kernel
theorem part_mnj : scan (.fork initial deck) 15 f_mnj 3 1042 1339 = true := by decide +kernel
theorem part_mnk : scan (.fork initial deck) 15 f_mnk 3 1142 1340 = true := by decide +kernel
theorem part_mnl : scan (.fork initial deck) 15 f_mnl 3 1242 1341 = true := by decide +kernel
theorem part_mnm : scan (.fork initial deck) 15 f_mnm 3 1342 1342 = true := by decide +kernel
theorem part_mnn : scan (.fork initial deck) 15 f_mnn 3 1442 1343 = true := by decide +kernel
theorem part_mno : scan (.fork initial deck) 15 f_mno 3 1542 1344 = true := by decide +kernel
theorem part_mn : scan (.fork initial deck) 16 f_mn 2 142 133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mna
  · apply takeCell
    · decide +kernel
    · exact part_mnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mnj
  · apply takeCell
    · decide +kernel
    · exact part_mnk
  · apply takeCell
    · decide +kernel
    · exact part_mnl
  · apply takeCell
    · decide +kernel
    · exact part_mnm
  · apply takeCell
    · decide +kernel
    · exact part_mnn
  · apply takeCell
    · decide +kernel
    · exact part_mno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mobn : scan (.fork initial deck) 14 f_mobn 4 13252 13423 = true := by decide +kernel
theorem part_mobqjj : scan (.fork initial deck) 12 f_mobqjj 6 1006252 1342699 = true := by decide +kernel
theorem part_mobqjk : scan (.fork initial deck) 12 f_mobqjk 6 1106252 1342700 = true := by decide +kernel
theorem part_mobqjo : scan (.fork initial deck) 12 f_mobqjo 6 1506252 1342704 = true := by decide +kernel
theorem part_mobqjq : scan (.fork initial deck) 12 f_mobqjq 6 1706252 1342706 = true := by decide +kernel
theorem part_mobqj : scan (.fork initial deck) 13 f_mobqj 5 106252 134269 = true := by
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
    · exact part_mobqjj
  · apply takeCell
    · decide +kernel
    · exact part_mobqjk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mobqjo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mobqjq
  · decide +kernel
  · decide +kernel

theorem part_mobq : scan (.fork initial deck) 14 f_mobq 4 16252 13426 = true := by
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
    · exact part_mobqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mob : scan (.fork initial deck) 15 f_mob 3 252 1341 = true := by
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
    · exact part_mobn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mobq
  · decide +kernel
  · decide +kernel

theorem part_moca : scan (.fork initial deck) 14 f_moca 4 352 13420 = true := by decide +kernel
theorem part_mocc : scan (.fork initial deck) 14 f_mocc 4 2352 13422 = true := by decide +kernel
theorem part_moci : scan (.fork initial deck) 14 f_moci 4 8352 13428 = true := by decide +kernel
theorem part_mock : scan (.fork initial deck) 14 f_mock 4 10352 13430 = true := by decide +kernel
theorem part_moc : scan (.fork initial deck) 15 f_moc 3 352 1342 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_moca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mocc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_moci
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mock
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mog : scan (.fork initial deck) 15 f_mog 3 752 1346 = true := by decide +kernel
theorem part_mok : scan (.fork initial deck) 15 f_mok 3 1152 1350 = true := by decide +kernel
theorem part_mol : scan (.fork initial deck) 15 f_mol 3 1252 1351 = true := by decide +kernel
theorem part_mop : scan (.fork initial deck) 15 f_mop 3 1652 1355 = true := by decide +kernel
theorem part_moq : scan (.fork initial deck) 15 f_moq 3 1752 1356 = true := by decide +kernel
theorem part_morc : scan (.fork initial deck) 14 f_morc 4 3852 13572 = true := by decide +kernel
theorem part_more : scan (.fork initial deck) 14 f_more 4 5852 13574 = true := by decide +kernel
theorem part_morg : scan (.fork initial deck) 14 f_morg 4 7852 13576 = true := by decide +kernel
theorem part_morh : scan (.fork initial deck) 14 f_morh 4 8852 13577 = true := by decide +kernel
theorem part_morl : scan (.fork initial deck) 14 f_morl 4 12852 13581 = true := by decide +kernel
theorem part_mor : scan (.fork initial deck) 15 f_mor 3 1852 1357 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_morc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_more
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_morg
  · apply takeCell
    · decide +kernel
    · exact part_morh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_morl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mos : scan (.fork initial deck) 15 f_mos 3 1952 1358 = true := by decide +kernel
theorem part_mo : scan (.fork initial deck) 16 f_mo 2 152 134 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mob
  · apply takeCell
    · decide +kernel
    · exact part_moc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mog
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mok
  · apply takeCell
    · decide +kernel
    · exact part_mol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mop
  · apply takeCell
    · decide +kernel
    · exact part_moq
  · apply takeCell
    · decide +kernel
    · exact part_mor
  · apply takeCell
    · decide +kernel
    · exact part_mos

theorem part_mpb : scan (.fork initial deck) 15 f_mpb 3 262 1351 = true := by decide +kernel
theorem part_mpje : scan (.fork initial deck) 14 f_mpje 4 5062 13594 = true := by decide +kernel
theorem part_mpji : scan (.fork initial deck) 14 f_mpji 4 9062 13598 = true := by decide +kernel
theorem part_mpjj : scan (.fork initial deck) 14 f_mpjj 4 10062 13599 = true := by decide +kernel
theorem part_mpjl : scan (.fork initial deck) 14 f_mpjl 4 12062 13601 = true := by decide +kernel
theorem part_mpjn : scan (.fork initial deck) 14 f_mpjn 4 14062 13603 = true := by decide +kernel
theorem part_mpj : scan (.fork initial deck) 15 f_mpj 3 1062 1359 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mpje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mpji
  · apply takeCell
    · decide +kernel
    · exact part_mpjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mpjl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mpjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mp : scan (.fork initial deck) 16 f_mp 2 162 135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mpb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mqa : scan (.fork initial deck) 15 f_mqa 3 172 1360 = true := by decide +kernel
theorem part_mqc : scan (.fork initial deck) 15 f_mqc 3 372 1362 = true := by decide +kernel
theorem part_mqd : scan (.fork initial deck) 15 f_mqd 3 472 1363 = true := by decide +kernel
theorem part_mqeaa : scan (.fork initial deck) 13 f_mqeaa 5 572 136400 = true := by decide +kernel
theorem part_mqeac : scan (.fork initial deck) 13 f_mqeac 5 20572 136402 = true := by decide +kernel
theorem part_mqeak : scan (.fork initial deck) 13 f_mqeak 5 100572 136410 = true := by decide +kernel
theorem part_mqeam : scan (.fork initial deck) 13 f_mqeam 5 120572 136412 = true := by decide +kernel
theorem part_mqea : scan (.fork initial deck) 14 f_mqea 4 572 13640 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mqeaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqeac
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqeak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqeam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mqee : scan (.fork initial deck) 14 f_mqee 4 4572 13644 = true := by decide +kernel
theorem part_mqeg : scan (.fork initial deck) 14 f_mqeg 4 6572 13646 = true := by decide +kernel
theorem part_mqeh : scan (.fork initial deck) 14 f_mqeh 4 7572 13647 = true := by decide +kernel
theorem part_mqei : scan (.fork initial deck) 14 f_mqei 4 8572 13648 = true := by decide +kernel
theorem part_mqej : scan (.fork initial deck) 14 f_mqej 4 9572 13649 = true := by decide +kernel
theorem part_mqem : scan (.fork initial deck) 14 f_mqem 4 12572 13652 = true := by decide +kernel
theorem part_mqeo : scan (.fork initial deck) 14 f_mqeo 4 14572 13654 = true := by decide +kernel
theorem part_mqeq : scan (.fork initial deck) 14 f_mqeq 4 16572 13656 = true := by decide +kernel
theorem part_mqer : scan (.fork initial deck) 14 f_mqer 4 17572 13657 = true := by decide +kernel
theorem part_mqes : scan (.fork initial deck) 14 f_mqes 4 18572 13658 = true := by decide +kernel
theorem part_mqe : scan (.fork initial deck) 15 f_mqe 3 572 1364 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mqea
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqeg
  · apply takeCell
    · decide +kernel
    · exact part_mqeh
  · apply takeCell
    · decide +kernel
    · exact part_mqei
  · apply takeCell
    · decide +kernel
    · exact part_mqej
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqeq
  · apply takeCell
    · decide +kernel
    · exact part_mqer
  · apply takeCell
    · decide +kernel
    · exact part_mqes

theorem part_mqf : scan (.fork initial deck) 15 f_mqf 3 672 1365 = true := by decide +kernel
theorem part_mqgc : scan (.fork initial deck) 14 f_mqgc 4 2772 13662 = true := by decide +kernel
theorem part_mqge : scan (.fork initial deck) 14 f_mqge 4 4772 13664 = true := by decide +kernel
theorem part_mqgf : scan (.fork initial deck) 14 f_mqgf 4 5772 13665 = true := by decide +kernel
theorem part_mqgg : scan (.fork initial deck) 14 f_mqgg 4 6772 13666 = true := by decide +kernel
theorem part_mqgh : scan (.fork initial deck) 14 f_mqgh 4 7772 13667 = true := by decide +kernel
theorem part_mqgi : scan (.fork initial deck) 14 f_mqgi 4 8772 13668 = true := by decide +kernel
theorem part_mqgk : scan (.fork initial deck) 14 f_mqgk 4 10772 13670 = true := by decide +kernel
theorem part_mqgm : scan (.fork initial deck) 14 f_mqgm 4 12772 13672 = true := by decide +kernel
theorem part_mqgn : scan (.fork initial deck) 14 f_mqgn 4 13772 13673 = true := by decide +kernel
theorem part_mqgoo : scan (.fork initial deck) 13 f_mqgoo 5 154772 136754 = true := by decide +kernel
theorem part_mqgoq : scan (.fork initial deck) 13 f_mqgoq 5 174772 136756 = true := by decide +kernel
theorem part_mqgor : scan (.fork initial deck) 13 f_mqgor 5 184772 136757 = true := by decide +kernel
theorem part_mqgos : scan (.fork initial deck) 13 f_mqgos 5 194772 136758 = true := by decide +kernel
theorem part_mqgo : scan (.fork initial deck) 14 f_mqgo 4 14772 13674 = true := by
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
    · exact part_mqgoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqgoq
  · apply takeCell
    · decide +kernel
    · exact part_mqgor
  · apply takeCell
    · decide +kernel
    · exact part_mqgos

theorem part_mqgp : scan (.fork initial deck) 14 f_mqgp 4 15772 13675 = true := by decide +kernel
theorem part_mqgq : scan (.fork initial deck) 14 f_mqgq 4 16772 13676 = true := by decide +kernel
theorem part_mqgr : scan (.fork initial deck) 14 f_mqgr 4 17772 13677 = true := by decide +kernel
theorem part_mqgs : scan (.fork initial deck) 14 f_mqgs 4 18772 13678 = true := by decide +kernel
theorem part_mqg : scan (.fork initial deck) 15 f_mqg 3 772 1366 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqge
  · apply takeCell
    · decide +kernel
    · exact part_mqgf
  · apply takeCell
    · decide +kernel
    · exact part_mqgg
  · apply takeCell
    · decide +kernel
    · exact part_mqgh
  · apply takeCell
    · decide +kernel
    · exact part_mqgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqgm
  · apply takeCell
    · decide +kernel
    · exact part_mqgn
  · apply takeCell
    · decide +kernel
    · exact part_mqgo
  · apply takeCell
    · decide +kernel
    · exact part_mqgp
  · apply takeCell
    · decide +kernel
    · exact part_mqgq
  · apply takeCell
    · decide +kernel
    · exact part_mqgr
  · apply takeCell
    · decide +kernel
    · exact part_mqgs

theorem part_mqh : scan (.fork initial deck) 15 f_mqh 3 872 1367 = true := by decide +kernel
theorem part_mqia : scan (.fork initial deck) 14 f_mqia 4 972 13680 = true := by decide +kernel
theorem part_mqie : scan (.fork initial deck) 14 f_mqie 4 4972 13684 = true := by decide +kernel
theorem part_mqii : scan (.fork initial deck) 14 f_mqii 4 8972 13688 = true := by decide +kernel
theorem part_mqik : scan (.fork initial deck) 14 f_mqik 4 10972 13690 = true := by decide +kernel
theorem part_mqio : scan (.fork initial deck) 14 f_mqio 4 14972 13694 = true := by decide +kernel
theorem part_mqi : scan (.fork initial deck) 15 f_mqi 3 972 1368 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mqia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mqj : scan (.fork initial deck) 15 f_mqj 3 1072 1369 = true := by decide +kernel
theorem part_mqkc : scan (.fork initial deck) 14 f_mqkc 4 3172 13702 = true := by decide +kernel
theorem part_mqkg : scan (.fork initial deck) 14 f_mqkg 4 7172 13706 = true := by decide +kernel
theorem part_mqki : scan (.fork initial deck) 14 f_mqki 4 9172 13708 = true := by decide +kernel
theorem part_mqkk : scan (.fork initial deck) 14 f_mqkk 4 11172 13710 = true := by decide +kernel
theorem part_mqkl : scan (.fork initial deck) 14 f_mqkl 4 12172 13711 = true := by decide +kernel
theorem part_mqkm : scan (.fork initial deck) 14 f_mqkm 4 13172 13712 = true := by decide +kernel
theorem part_mqks : scan (.fork initial deck) 14 f_mqks 4 19172 13718 = true := by decide +kernel
theorem part_mqk : scan (.fork initial deck) 15 f_mqk 3 1172 1370 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqkk
  · apply takeCell
    · decide +kernel
    · exact part_mqkl
  · apply takeCell
    · decide +kernel
    · exact part_mqkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqks

theorem part_mql : scan (.fork initial deck) 15 f_mql 3 1272 1371 = true := by decide +kernel
theorem part_mqma : scan (.fork initial deck) 14 f_mqma 4 1372 13720 = true := by decide +kernel
theorem part_mqme : scan (.fork initial deck) 14 f_mqme 4 5372 13724 = true := by decide +kernel
theorem part_mqmh : scan (.fork initial deck) 14 f_mqmh 4 8372 13727 = true := by decide +kernel
theorem part_mqmic : scan (.fork initial deck) 13 f_mqmic 5 29372 137282 = true := by decide +kernel
theorem part_mqmii : scan (.fork initial deck) 13 f_mqmii 5 89372 137288 = true := by decide +kernel
theorem part_mqmim : scan (.fork initial deck) 13 f_mqmim 5 129372 137292 = true := by decide +kernel
theorem part_mqmin : scan (.fork initial deck) 13 f_mqmin 5 139372 137293 = true := by decide +kernel
theorem part_mqmio : scan (.fork initial deck) 13 f_mqmio 5 149372 137294 = true := by decide +kernel
theorem part_mqmi : scan (.fork initial deck) 14 f_mqmi 4 9372 13728 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqmic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqmii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqmim
  · apply takeCell
    · decide +kernel
    · exact part_mqmin
  · apply takeCell
    · decide +kernel
    · exact part_mqmio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mqmj : scan (.fork initial deck) 14 f_mqmj 4 10372 13729 = true := by decide +kernel
theorem part_mqmk : scan (.fork initial deck) 14 f_mqmk 4 11372 13730 = true := by decide +kernel
theorem part_mqmm : scan (.fork initial deck) 14 f_mqmm 4 13372 13732 = true := by decide +kernel
theorem part_mqmn : scan (.fork initial deck) 14 f_mqmn 4 14372 13733 = true := by decide +kernel
theorem part_mqmp : scan (.fork initial deck) 14 f_mqmp 4 16372 13735 = true := by decide +kernel
theorem part_mqmq : scan (.fork initial deck) 14 f_mqmq 4 17372 13736 = true := by decide +kernel
theorem part_mqms : scan (.fork initial deck) 14 f_mqms 4 19372 13738 = true := by decide +kernel
theorem part_mqm : scan (.fork initial deck) 15 f_mqm 3 1372 1372 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mqma
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqme
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqmh
  · apply takeCell
    · decide +kernel
    · exact part_mqmi
  · apply takeCell
    · decide +kernel
    · exact part_mqmj
  · apply takeCell
    · decide +kernel
    · exact part_mqmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqmm
  · apply takeCell
    · decide +kernel
    · exact part_mqmn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqmp
  · apply takeCell
    · decide +kernel
    · exact part_mqmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqms

theorem part_mqn : scan (.fork initial deck) 15 f_mqn 3 1472 1373 = true := by decide +kernel
theorem part_mqoc : scan (.fork initial deck) 14 f_mqoc 4 3572 13742 = true := by decide +kernel
theorem part_mqog : scan (.fork initial deck) 14 f_mqog 4 7572 13746 = true := by decide +kernel
theorem part_mqok : scan (.fork initial deck) 14 f_mqok 4 11572 13750 = true := by decide +kernel
theorem part_mqom : scan (.fork initial deck) 14 f_mqom 4 13572 13752 = true := by decide +kernel
theorem part_mqon : scan (.fork initial deck) 14 f_mqon 4 14572 13753 = true := by decide +kernel
theorem part_mqoo : scan (.fork initial deck) 14 f_mqoo 4 15572 13754 = true := by decide +kernel
theorem part_mqoq : scan (.fork initial deck) 14 f_mqoq 4 17572 13756 = true := by decide +kernel
theorem part_mqosi : scan (.fork initial deck) 13 f_mqosi 5 99572 137588 = true := by decide +kernel
theorem part_mqoso : scan (.fork initial deck) 13 f_mqoso 5 159572 137594 = true := by decide +kernel
theorem part_mqosp : scan (.fork initial deck) 13 f_mqosp 5 169572 137595 = true := by decide +kernel
theorem part_mqos : scan (.fork initial deck) 14 f_mqos 4 19572 13758 = true := by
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
    · exact part_mqosi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqoso
  · apply takeCell
    · decide +kernel
    · exact part_mqosp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mqo : scan (.fork initial deck) 15 f_mqo 3 1572 1374 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqoc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqog
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqom
  · apply takeCell
    · decide +kernel
    · exact part_mqon
  · apply takeCell
    · decide +kernel
    · exact part_mqoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqos

theorem part_mqpa : scan (.fork initial deck) 14 f_mqpa 4 1672 13750 = true := by decide +kernel
theorem part_mqpb : scan (.fork initial deck) 14 f_mqpb 4 2672 13751 = true := by decide +kernel
theorem part_mqpd : scan (.fork initial deck) 14 f_mqpd 4 4672 13753 = true := by decide +kernel
theorem part_mqpe : scan (.fork initial deck) 14 f_mqpe 4 5672 13754 = true := by decide +kernel
theorem part_mqpf : scan (.fork initial deck) 14 f_mqpf 4 6672 13755 = true := by decide +kernel
theorem part_mqph : scan (.fork initial deck) 14 f_mqph 4 8672 13757 = true := by decide +kernel
theorem part_mqpi : scan (.fork initial deck) 14 f_mqpi 4 9672 13758 = true := by decide +kernel
theorem part_mqpj : scan (.fork initial deck) 14 f_mqpj 4 10672 13759 = true := by decide +kernel
theorem part_mqpk : scan (.fork initial deck) 14 f_mqpk 4 11672 13760 = true := by decide +kernel
theorem part_mqp : scan (.fork initial deck) 15 f_mqp 3 1672 1375 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mqpa
  · apply takeCell
    · decide +kernel
    · exact part_mqpb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqpd
  · apply takeCell
    · decide +kernel
    · exact part_mqpe
  · apply takeCell
    · decide +kernel
    · exact part_mqpf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqph
  · apply takeCell
    · decide +kernel
    · exact part_mqpi
  · apply takeCell
    · decide +kernel
    · exact part_mqpj
  · apply takeCell
    · decide +kernel
    · exact part_mqpk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mqqe : scan (.fork initial deck) 14 f_mqqe 4 5772 13764 = true := by decide +kernel
theorem part_mqqm : scan (.fork initial deck) 14 f_mqqm 4 13772 13772 = true := by decide +kernel
theorem part_mqqo : scan (.fork initial deck) 14 f_mqqo 4 15772 13774 = true := by decide +kernel
theorem part_mqqq : scan (.fork initial deck) 14 f_mqqq 4 17772 13776 = true := by decide +kernel
theorem part_mqqs : scan (.fork initial deck) 14 f_mqqs 4 19772 13778 = true := by decide +kernel
theorem part_mqq : scan (.fork initial deck) 15 f_mqq 3 1772 1376 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqqs

theorem part_mqr : scan (.fork initial deck) 15 f_mqr 3 1872 1377 = true := by decide +kernel
theorem part_mqs : scan (.fork initial deck) 15 f_mqs 3 1972 1378 = true := by decide +kernel
theorem part_mq : scan (.fork initial deck) 16 f_mq 2 172 136 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mqc
  · apply takeCell
    · decide +kernel
    · exact part_mqd
  · apply takeCell
    · decide +kernel
    · exact part_mqe
  · apply takeCell
    · decide +kernel
    · exact part_mqf
  · apply takeCell
    · decide +kernel
    · exact part_mqg
  · apply takeCell
    · decide +kernel
    · exact part_mqh
  · apply takeCell
    · decide +kernel
    · exact part_mqi
  · apply takeCell
    · decide +kernel
    · exact part_mqj
  · apply takeCell
    · decide +kernel
    · exact part_mqk
  · apply takeCell
    · decide +kernel
    · exact part_mql
  · apply takeCell
    · decide +kernel
    · exact part_mqm
  · apply takeCell
    · decide +kernel
    · exact part_mqn
  · apply takeCell
    · decide +kernel
    · exact part_mqo
  · apply takeCell
    · decide +kernel
    · exact part_mqp
  · apply takeCell
    · decide +kernel
    · exact part_mqq
  · apply takeCell
    · decide +kernel
    · exact part_mqr
  · apply takeCell
    · decide +kernel
    · exact part_mqs

theorem part_mra : scan (.fork initial deck) 15 f_mra 3 182 1370 = true := by decide +kernel
theorem part_mrb : scan (.fork initial deck) 15 f_mrb 3 282 1371 = true := by decide +kernel
theorem part_mrc : scan (.fork initial deck) 15 f_mrc 3 382 1372 = true := by decide +kernel
theorem part_mrd : scan (.fork initial deck) 15 f_mrd 3 482 1373 = true := by decide +kernel
theorem part_mre : scan (.fork initial deck) 15 f_mre 3 582 1374 = true := by decide +kernel
theorem part_mrf : scan (.fork initial deck) 15 f_mrf 3 682 1375 = true := by decide +kernel
theorem part_mrj : scan (.fork initial deck) 15 f_mrj 3 1082 1379 = true := by decide +kernel
theorem part_mrn : scan (.fork initial deck) 15 f_mrn 3 1482 1383 = true := by decide +kernel
theorem part_mro : scan (.fork initial deck) 15 f_mro 3 1582 1384 = true := by decide +kernel
theorem part_mrr : scan (.fork initial deck) 15 f_mrr 3 1882 1387 = true := by decide +kernel
theorem part_mr : scan (.fork initial deck) 16 f_mr 2 182 137 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mra
  · apply takeCell
    · decide +kernel
    · exact part_mrb
  · apply takeCell
    · decide +kernel
    · exact part_mrc
  · apply takeCell
    · decide +kernel
    · exact part_mrd
  · apply takeCell
    · decide +kernel
    · exact part_mre
  · apply takeCell
    · decide +kernel
    · exact part_mrf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mrn
  · apply takeCell
    · decide +kernel
    · exact part_mro
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mrr
  · decide +kernel

theorem part_msa : scan (.fork initial deck) 15 f_msa 3 192 1380 = true := by decide +kernel
theorem part_msb : scan (.fork initial deck) 15 f_msb 3 292 1381 = true := by decide +kernel
theorem part_msc : scan (.fork initial deck) 15 f_msc 3 392 1382 = true := by decide +kernel
theorem part_msd : scan (.fork initial deck) 15 f_msd 3 492 1383 = true := by decide +kernel
theorem part_mse : scan (.fork initial deck) 15 f_mse 3 592 1384 = true := by decide +kernel
theorem part_msfg : scan (.fork initial deck) 14 f_msfg 4 6692 13856 = true := by decide +kernel
theorem part_msfh : scan (.fork initial deck) 14 f_msfh 4 7692 13857 = true := by decide +kernel
theorem part_msfk : scan (.fork initial deck) 14 f_msfk 4 10692 13860 = true := by decide +kernel
theorem part_msfl : scan (.fork initial deck) 14 f_msfl 4 11692 13861 = true := by decide +kernel
theorem part_msfm : scan (.fork initial deck) 14 f_msfm 4 12692 13862 = true := by decide +kernel
theorem part_msfn : scan (.fork initial deck) 14 f_msfn 4 13692 13863 = true := by decide +kernel
theorem part_msfr : scan (.fork initial deck) 14 f_msfr 4 17692 13867 = true := by decide +kernel
theorem part_msf : scan (.fork initial deck) 15 f_msf 3 692 1385 = true := by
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
    · exact part_msfg
  · apply takeCell
    · decide +kernel
    · exact part_msfh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msfk
  · apply takeCell
    · decide +kernel
    · exact part_msfl
  · apply takeCell
    · decide +kernel
    · exact part_msfm
  · apply takeCell
    · decide +kernel
    · exact part_msfn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msfr
  · decide +kernel

theorem part_msgc : scan (.fork initial deck) 14 f_msgc 4 2792 13862 = true := by decide +kernel
theorem part_msge : scan (.fork initial deck) 14 f_msge 4 4792 13864 = true := by decide +kernel
theorem part_msgf : scan (.fork initial deck) 14 f_msgf 4 5792 13865 = true := by decide +kernel
theorem part_msggg : scan (.fork initial deck) 13 f_msggg 5 66792 138666 = true := by decide +kernel
theorem part_msggi : scan (.fork initial deck) 13 f_msggi 5 86792 138668 = true := by decide +kernel
theorem part_msggk : scan (.fork initial deck) 13 f_msggk 5 106792 138670 = true := by decide +kernel
theorem part_msggm : scan (.fork initial deck) 13 f_msggm 5 126792 138672 = true := by decide +kernel
theorem part_msgg : scan (.fork initial deck) 14 f_msgg 4 6792 13866 = true := by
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
    · exact part_msggg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msggi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msggk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msggm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_msgi : scan (.fork initial deck) 14 f_msgi 4 8792 13868 = true := by decide +kernel
theorem part_msgk : scan (.fork initial deck) 14 f_msgk 4 10792 13870 = true := by decide +kernel
theorem part_msgm : scan (.fork initial deck) 14 f_msgm 4 12792 13872 = true := by decide +kernel
theorem part_msgn : scan (.fork initial deck) 14 f_msgn 4 13792 13873 = true := by decide +kernel
theorem part_msgo : scan (.fork initial deck) 14 f_msgo 4 14792 13874 = true := by decide +kernel
theorem part_msgp : scan (.fork initial deck) 14 f_msgp 4 15792 13875 = true := by decide +kernel
theorem part_msgr : scan (.fork initial deck) 14 f_msgr 4 17792 13877 = true := by decide +kernel
theorem part_msg : scan (.fork initial deck) 15 f_msg 3 792 1386 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msge
  · apply takeCell
    · decide +kernel
    · exact part_msgf
  · apply takeCell
    · decide +kernel
    · exact part_msgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msgm
  · apply takeCell
    · decide +kernel
    · exact part_msgn
  · apply takeCell
    · decide +kernel
    · exact part_msgo
  · apply takeCell
    · decide +kernel
    · exact part_msgp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msgr
  · decide +kernel

theorem part_msh : scan (.fork initial deck) 15 f_msh 3 892 1387 = true := by decide +kernel
theorem part_msi : scan (.fork initial deck) 15 f_msi 3 992 1388 = true := by decide +kernel
theorem part_msj : scan (.fork initial deck) 15 f_msj 3 1092 1389 = true := by decide +kernel
theorem part_mske : scan (.fork initial deck) 14 f_mske 4 5192 13904 = true := by decide +kernel
theorem part_mskg : scan (.fork initial deck) 14 f_mskg 4 7192 13906 = true := by decide +kernel
theorem part_mski : scan (.fork initial deck) 14 f_mski 4 9192 13908 = true := by decide +kernel
theorem part_mskk : scan (.fork initial deck) 14 f_mskk 4 11192 13910 = true := by decide +kernel
theorem part_mskq : scan (.fork initial deck) 14 f_mskq 4 17192 13916 = true := by decide +kernel
theorem part_mskr : scan (.fork initial deck) 14 f_mskr 4 18192 13917 = true := by decide +kernel
theorem part_msks : scan (.fork initial deck) 14 f_msks 4 19192 13918 = true := by decide +kernel
theorem part_msk : scan (.fork initial deck) 15 f_msk 3 1192 1390 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mske
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mskg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mski
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mskk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mskq
  · apply takeCell
    · decide +kernel
    · exact part_mskr
  · apply takeCell
    · decide +kernel
    · exact part_msks

theorem part_msl : scan (.fork initial deck) 15 f_msl 3 1292 1391 = true := by decide +kernel
theorem part_msmq : scan (.fork initial deck) 14 f_msmq 4 17392 13936 = true := by decide +kernel
theorem part_msmr : scan (.fork initial deck) 14 f_msmr 4 18392 13937 = true := by decide +kernel
theorem part_msms : scan (.fork initial deck) 14 f_msms 4 19392 13938 = true := by decide +kernel
theorem part_msm : scan (.fork initial deck) 15 f_msm 3 1392 1392 = true := by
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
    · exact part_msmq
  · apply takeCell
    · decide +kernel
    · exact part_msmr
  · apply takeCell
    · decide +kernel
    · exact part_msms

theorem part_msn : scan (.fork initial deck) 15 f_msn 3 1492 1393 = true := by decide +kernel
theorem part_msoi : scan (.fork initial deck) 14 f_msoi 4 9592 13948 = true := by decide +kernel
theorem part_msok : scan (.fork initial deck) 14 f_msok 4 11592 13950 = true := by decide +kernel
theorem part_msom : scan (.fork initial deck) 14 f_msom 4 13592 13952 = true := by decide +kernel
theorem part_mson : scan (.fork initial deck) 14 f_mson 4 14592 13953 = true := by decide +kernel
theorem part_msoo : scan (.fork initial deck) 14 f_msoo 4 15592 13954 = true := by decide +kernel
theorem part_msoq : scan (.fork initial deck) 14 f_msoq 4 17592 13956 = true := by decide +kernel
theorem part_msor : scan (.fork initial deck) 14 f_msor 4 18592 13957 = true := by decide +kernel
theorem part_msos : scan (.fork initial deck) 14 f_msos 4 19592 13958 = true := by decide +kernel
theorem part_mso : scan (.fork initial deck) 15 f_mso 3 1592 1394 = true := by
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
    · exact part_msoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msom
  · apply takeCell
    · decide +kernel
    · exact part_mson
  · apply takeCell
    · decide +kernel
    · exact part_msoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msoq
  · apply takeCell
    · decide +kernel
    · exact part_msor
  · apply takeCell
    · decide +kernel
    · exact part_msos

theorem part_msp : scan (.fork initial deck) 15 f_msp 3 1692 1395 = true := by decide +kernel
theorem part_msq : scan (.fork initial deck) 15 f_msq 3 1792 1396 = true := by decide +kernel
theorem part_msrh : scan (.fork initial deck) 14 f_msrh 4 8892 13977 = true := by decide +kernel
theorem part_msrj : scan (.fork initial deck) 14 f_msrj 4 10892 13979 = true := by decide +kernel
theorem part_msrk : scan (.fork initial deck) 14 f_msrk 4 11892 13980 = true := by decide +kernel
theorem part_msr : scan (.fork initial deck) 15 f_msr 3 1892 1397 = true := by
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
    · exact part_msrh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msrj
  · apply takeCell
    · decide +kernel
    · exact part_msrk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_mssa : scan (.fork initial deck) 14 f_mssa 4 1992 13980 = true := by decide +kernel
theorem part_mssc : scan (.fork initial deck) 14 f_mssc 4 3992 13982 = true := by decide +kernel
theorem part_msse : scan (.fork initial deck) 14 f_msse 4 5992 13984 = true := by decide +kernel
theorem part_mssm : scan (.fork initial deck) 14 f_mssm 4 13992 13992 = true := by decide +kernel
theorem part_msso : scan (.fork initial deck) 14 f_msso 4 15992 13994 = true := by decide +kernel
theorem part_mssq : scan (.fork initial deck) 14 f_mssq 4 17992 13996 = true := by decide +kernel
theorem part_msss : scan (.fork initial deck) 14 f_msss 4 19992 13998 = true := by decide +kernel
theorem part_mss : scan (.fork initial deck) 15 f_mss 3 1992 1398 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_mssa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mssc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msse
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mssm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_mssq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_msss

theorem part_ms : scan (.fork initial deck) 16 f_ms 2 192 138 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_msa
  · apply takeCell
    · decide +kernel
    · exact part_msb
  · apply takeCell
    · decide +kernel
    · exact part_msc
  · apply takeCell
    · decide +kernel
    · exact part_msd
  · apply takeCell
    · decide +kernel
    · exact part_mse
  · apply takeCell
    · decide +kernel
    · exact part_msf
  · apply takeCell
    · decide +kernel
    · exact part_msg
  · apply takeCell
    · decide +kernel
    · exact part_msh
  · apply takeCell
    · decide +kernel
    · exact part_msi
  · apply takeCell
    · decide +kernel
    · exact part_msj
  · apply takeCell
    · decide +kernel
    · exact part_msk
  · apply takeCell
    · decide +kernel
    · exact part_msl
  · apply takeCell
    · decide +kernel
    · exact part_msm
  · apply takeCell
    · decide +kernel
    · exact part_msn
  · apply takeCell
    · decide +kernel
    · exact part_mso
  · apply takeCell
    · decide +kernel
    · exact part_msp
  · apply takeCell
    · decide +kernel
    · exact part_msq
  · apply takeCell
    · decide +kernel
    · exact part_msr
  · apply takeCell
    · decide +kernel
    · exact part_mss

theorem part_m : scan (.fork initial deck) 17 f_m 1 12 12 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ma
  · apply takeCell
    · decide +kernel
    · exact part_mb
  · apply takeCell
    · decide +kernel
    · exact part_mc
  · apply takeCell
    · decide +kernel
    · exact part_md
  · apply takeCell
    · decide +kernel
    · exact part_me
  · apply takeCell
    · decide +kernel
    · exact part_mf
  · apply takeCell
    · decide +kernel
    · exact part_mg
  · apply takeCell
    · decide +kernel
    · exact part_mh
  · apply takeCell
    · decide +kernel
    · exact part_mi
  · apply takeCell
    · decide +kernel
    · exact part_mj
  · apply takeCell
    · decide +kernel
    · exact part_mk
  · apply takeCell
    · decide +kernel
    · exact part_ml
  · apply takeCell
    · decide +kernel
    · exact part_mm
  · apply takeCell
    · decide +kernel
    · exact part_mn
  · apply takeCell
    · decide +kernel
    · exact part_mo
  · apply takeCell
    · decide +kernel
    · exact part_mp
  · apply takeCell
    · decide +kernel
    · exact part_mq
  · apply takeCell
    · decide +kernel
    · exact part_mr
  · apply takeCell
    · decide +kernel
    · exact part_ms

end FourPhase.Prefix.Exacts
