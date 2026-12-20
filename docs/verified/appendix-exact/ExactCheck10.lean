import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_kaaa : scan (.fork initial deck) 14 f_kaaa 4 10 10000 = true := by decide +kernel
theorem part_kaac : scan (.fork initial deck) 14 f_kaac 4 2010 10002 = true := by decide +kernel
theorem part_kaaj : scan (.fork initial deck) 14 f_kaaj 4 9010 10009 = true := by decide +kernel
theorem part_kaak : scan (.fork initial deck) 14 f_kaak 4 10010 10010 = true := by decide +kernel
theorem part_kaam : scan (.fork initial deck) 14 f_kaam 4 12010 10012 = true := by decide +kernel
theorem part_kaan : scan (.fork initial deck) 14 f_kaan 4 13010 10013 = true := by decide +kernel
theorem part_kaao : scan (.fork initial deck) 14 f_kaao 4 14010 10014 = true := by decide +kernel
theorem part_kaas : scan (.fork initial deck) 14 f_kaas 4 18010 10018 = true := by decide +kernel
theorem part_kaa : scan (.fork initial deck) 15 f_kaa 3 10 1000 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kaaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaac
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaaj
  · apply takeCell
    · decide +kernel
    · exact part_kaak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaam
  · apply takeCell
    · decide +kernel
    · exact part_kaan
  · apply takeCell
    · decide +kernel
    · exact part_kaao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaas

theorem part_kaba : scan (.fork initial deck) 14 f_kaba 4 110 10010 = true := by decide +kernel
theorem part_kabb : scan (.fork initial deck) 14 f_kabb 4 1110 10011 = true := by decide +kernel
theorem part_kabc : scan (.fork initial deck) 14 f_kabc 4 2110 10012 = true := by decide +kernel
theorem part_kabd : scan (.fork initial deck) 14 f_kabd 4 3110 10013 = true := by decide +kernel
theorem part_kabe : scan (.fork initial deck) 14 f_kabe 4 4110 10014 = true := by decide +kernel
theorem part_kabg : scan (.fork initial deck) 14 f_kabg 4 6110 10016 = true := by decide +kernel
theorem part_kabi : scan (.fork initial deck) 14 f_kabi 4 8110 10018 = true := by decide +kernel
theorem part_kabj : scan (.fork initial deck) 14 f_kabj 4 9110 10019 = true := by decide +kernel
theorem part_kab : scan (.fork initial deck) 15 f_kab 3 110 1001 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kaba
  · apply takeCell
    · decide +kernel
    · exact part_kabb
  · apply takeCell
    · decide +kernel
    · exact part_kabc
  · apply takeCell
    · decide +kernel
    · exact part_kabd
  · apply takeCell
    · decide +kernel
    · exact part_kabe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kabg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kabi
  · apply takeCell
    · decide +kernel
    · exact part_kabj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kaca : scan (.fork initial deck) 14 f_kaca 4 210 10020 = true := by decide +kernel
theorem part_kacb : scan (.fork initial deck) 14 f_kacb 4 1210 10021 = true := by decide +kernel
theorem part_kacca : scan (.fork initial deck) 13 f_kacca 5 2210 100220 = true := by decide +kernel
theorem part_kaccc : scan (.fork initial deck) 13 f_kaccc 5 22210 100222 = true := by decide +kernel
theorem part_kaccd : scan (.fork initial deck) 13 f_kaccd 5 32210 100223 = true := by decide +kernel
theorem part_kaccj : scan (.fork initial deck) 13 f_kaccj 5 92210 100229 = true := by decide +kernel
theorem part_kacck : scan (.fork initial deck) 13 f_kacck 5 102210 100230 = true := by decide +kernel
theorem part_kaccl : scan (.fork initial deck) 13 f_kaccl 5 112210 100231 = true := by decide +kernel
theorem part_kacc : scan (.fork initial deck) 14 f_kacc 4 2210 10022 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kacca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaccc
  · apply takeCell
    · decide +kernel
    · exact part_kaccd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaccj
  · apply takeCell
    · decide +kernel
    · exact part_kacck
  · apply takeCell
    · decide +kernel
    · exact part_kaccl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kacd : scan (.fork initial deck) 14 f_kacd 4 3210 10023 = true := by decide +kernel
theorem part_kace : scan (.fork initial deck) 14 f_kace 4 4210 10024 = true := by decide +kernel
theorem part_kacf : scan (.fork initial deck) 14 f_kacf 4 5210 10025 = true := by decide +kernel
theorem part_kacg : scan (.fork initial deck) 14 f_kacg 4 6210 10026 = true := by decide +kernel
theorem part_kach : scan (.fork initial deck) 14 f_kach 4 7210 10027 = true := by decide +kernel
theorem part_kacik : scan (.fork initial deck) 13 f_kacik 5 108210 100290 = true := by decide +kernel
theorem part_kacim : scan (.fork initial deck) 13 f_kacim 5 128210 100292 = true := by decide +kernel
theorem part_kacio : scan (.fork initial deck) 13 f_kacio 5 148210 100294 = true := by decide +kernel
theorem part_kaciq : scan (.fork initial deck) 13 f_kaciq 5 168210 100296 = true := by decide +kernel
theorem part_kaci : scan (.fork initial deck) 14 f_kaci 4 8210 10028 = true := by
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
    · exact part_kacik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kacim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kacio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaciq
  · decide +kernel
  · decide +kernel

theorem part_kacj : scan (.fork initial deck) 14 f_kacj 4 9210 10029 = true := by decide +kernel
theorem part_kack : scan (.fork initial deck) 14 f_kack 4 10210 10030 = true := by decide +kernel
theorem part_kacl : scan (.fork initial deck) 14 f_kacl 4 11210 10031 = true := by decide +kernel
theorem part_kacm : scan (.fork initial deck) 14 f_kacm 4 12210 10032 = true := by decide +kernel
theorem part_kaco : scan (.fork initial deck) 14 f_kaco 4 14210 10034 = true := by decide +kernel
theorem part_kacq : scan (.fork initial deck) 14 f_kacq 4 16210 10036 = true := by decide +kernel
theorem part_kac : scan (.fork initial deck) 15 f_kac 3 210 1002 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kaca
  · apply takeCell
    · decide +kernel
    · exact part_kacb
  · apply takeCell
    · decide +kernel
    · exact part_kacc
  · apply takeCell
    · decide +kernel
    · exact part_kacd
  · apply takeCell
    · decide +kernel
    · exact part_kace
  · apply takeCell
    · decide +kernel
    · exact part_kacf
  · apply takeCell
    · decide +kernel
    · exact part_kacg
  · apply takeCell
    · decide +kernel
    · exact part_kach
  · apply takeCell
    · decide +kernel
    · exact part_kaci
  · apply takeCell
    · decide +kernel
    · exact part_kacj
  · apply takeCell
    · decide +kernel
    · exact part_kack
  · apply takeCell
    · decide +kernel
    · exact part_kacl
  · apply takeCell
    · decide +kernel
    · exact part_kacm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaco
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kacq
  · decide +kernel
  · decide +kernel

theorem part_kadd : scan (.fork initial deck) 14 f_kadd 4 3310 10033 = true := by decide +kernel
theorem part_kade : scan (.fork initial deck) 14 f_kade 4 4310 10034 = true := by decide +kernel
theorem part_kadf : scan (.fork initial deck) 14 f_kadf 4 5310 10035 = true := by decide +kernel
theorem part_kadg : scan (.fork initial deck) 14 f_kadg 4 6310 10036 = true := by decide +kernel
theorem part_kadh : scan (.fork initial deck) 14 f_kadh 4 7310 10037 = true := by decide +kernel
theorem part_kadj : scan (.fork initial deck) 14 f_kadj 4 9310 10039 = true := by decide +kernel
theorem part_kadk : scan (.fork initial deck) 14 f_kadk 4 10310 10040 = true := by decide +kernel
theorem part_kad : scan (.fork initial deck) 15 f_kad 3 310 1003 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kadd
  · apply takeCell
    · decide +kernel
    · exact part_kade
  · apply takeCell
    · decide +kernel
    · exact part_kadf
  · apply takeCell
    · decide +kernel
    · exact part_kadg
  · apply takeCell
    · decide +kernel
    · exact part_kadh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kadj
  · apply takeCell
    · decide +kernel
    · exact part_kadk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kaea : scan (.fork initial deck) 14 f_kaea 4 410 10040 = true := by decide +kernel
theorem part_kaee : scan (.fork initial deck) 14 f_kaee 4 4410 10044 = true := by decide +kernel
theorem part_kaef : scan (.fork initial deck) 14 f_kaef 4 5410 10045 = true := by decide +kernel
theorem part_kaej : scan (.fork initial deck) 14 f_kaej 4 9410 10049 = true := by decide +kernel
theorem part_kaek : scan (.fork initial deck) 14 f_kaek 4 10410 10050 = true := by decide +kernel
theorem part_kaem : scan (.fork initial deck) 14 f_kaem 4 12410 10052 = true := by decide +kernel
theorem part_kaen : scan (.fork initial deck) 14 f_kaen 4 13410 10053 = true := by decide +kernel
theorem part_kaes : scan (.fork initial deck) 14 f_kaes 4 18410 10058 = true := by decide +kernel
theorem part_kae : scan (.fork initial deck) 15 f_kae 3 410 1004 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kaea
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaee
  · apply takeCell
    · decide +kernel
    · exact part_kaef
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaej
  · apply takeCell
    · decide +kernel
    · exact part_kaek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaem
  · apply takeCell
    · decide +kernel
    · exact part_kaen
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaes

theorem part_kafe : scan (.fork initial deck) 14 f_kafe 4 4510 10054 = true := by decide +kernel
theorem part_kaff : scan (.fork initial deck) 14 f_kaff 4 5510 10055 = true := by decide +kernel
theorem part_kafg : scan (.fork initial deck) 14 f_kafg 4 6510 10056 = true := by decide +kernel
theorem part_kafj : scan (.fork initial deck) 14 f_kafj 4 9510 10059 = true := by decide +kernel
theorem part_kafk : scan (.fork initial deck) 14 f_kafk 4 10510 10060 = true := by decide +kernel
theorem part_kafl : scan (.fork initial deck) 14 f_kafl 4 11510 10061 = true := by decide +kernel
theorem part_kafm : scan (.fork initial deck) 14 f_kafm 4 12510 10062 = true := by decide +kernel
theorem part_kafn : scan (.fork initial deck) 14 f_kafn 4 13510 10063 = true := by decide +kernel
theorem part_kafo : scan (.fork initial deck) 14 f_kafo 4 14510 10064 = true := by decide +kernel
theorem part_kaf : scan (.fork initial deck) 15 f_kaf 3 510 1005 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kafe
  · apply takeCell
    · decide +kernel
    · exact part_kaff
  · apply takeCell
    · decide +kernel
    · exact part_kafg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kafj
  · apply takeCell
    · decide +kernel
    · exact part_kafk
  · apply takeCell
    · decide +kernel
    · exact part_kafl
  · apply takeCell
    · decide +kernel
    · exact part_kafm
  · apply takeCell
    · decide +kernel
    · exact part_kafn
  · apply takeCell
    · decide +kernel
    · exact part_kafo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kage : scan (.fork initial deck) 14 f_kage 4 4610 10064 = true := by decide +kernel
theorem part_kagg : scan (.fork initial deck) 14 f_kagg 4 6610 10066 = true := by decide +kernel
theorem part_kagi : scan (.fork initial deck) 14 f_kagi 4 8610 10068 = true := by decide +kernel
theorem part_kagk : scan (.fork initial deck) 14 f_kagk 4 10610 10070 = true := by decide +kernel
theorem part_kagn : scan (.fork initial deck) 14 f_kagn 4 13610 10073 = true := by decide +kernel
theorem part_kag : scan (.fork initial deck) 15 f_kag 3 610 1006 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kage
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kagg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kagi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kagk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kagn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kah : scan (.fork initial deck) 15 f_kah 3 710 1007 = true := by decide +kernel
theorem part_kai : scan (.fork initial deck) 15 f_kai 3 810 1008 = true := by decide +kernel
theorem part_kaj : scan (.fork initial deck) 15 f_kaj 3 910 1009 = true := by decide +kernel
theorem part_kaka : scan (.fork initial deck) 14 f_kaka 4 1010 10100 = true := by decide +kernel
theorem part_kakc : scan (.fork initial deck) 14 f_kakc 4 3010 10102 = true := by decide +kernel
theorem part_kaki : scan (.fork initial deck) 14 f_kaki 4 9010 10108 = true := by decide +kernel
theorem part_kakk : scan (.fork initial deck) 14 f_kakk 4 11010 10110 = true := by decide +kernel
theorem part_kakq : scan (.fork initial deck) 14 f_kakq 4 17010 10116 = true := by decide +kernel
theorem part_kaks : scan (.fork initial deck) 14 f_kaks 4 19010 10118 = true := by decide +kernel
theorem part_kak : scan (.fork initial deck) 15 f_kak 3 1010 1010 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kaka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kakc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kakk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kakq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaks

theorem part_kal : scan (.fork initial deck) 15 f_kal 3 1110 1011 = true := by decide +kernel
theorem part_kam : scan (.fork initial deck) 15 f_kam 3 1210 1012 = true := by decide +kernel
theorem part_kao : scan (.fork initial deck) 15 f_kao 3 1410 1014 = true := by decide +kernel
theorem part_kaq : scan (.fork initial deck) 15 f_kaq 3 1610 1016 = true := by decide +kernel
theorem part_kas : scan (.fork initial deck) 15 f_kas 3 1810 1018 = true := by decide +kernel
theorem part_ka : scan (.fork initial deck) 16 f_ka 2 10 100 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kaa
  · apply takeCell
    · decide +kernel
    · exact part_kab
  · apply takeCell
    · decide +kernel
    · exact part_kac
  · apply takeCell
    · decide +kernel
    · exact part_kad
  · apply takeCell
    · decide +kernel
    · exact part_kae
  · apply takeCell
    · decide +kernel
    · exact part_kaf
  · apply takeCell
    · decide +kernel
    · exact part_kag
  · apply takeCell
    · decide +kernel
    · exact part_kah
  · apply takeCell
    · decide +kernel
    · exact part_kai
  · apply takeCell
    · decide +kernel
    · exact part_kaj
  · apply takeCell
    · decide +kernel
    · exact part_kak
  · apply takeCell
    · decide +kernel
    · exact part_kal
  · apply takeCell
    · decide +kernel
    · exact part_kam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kas

theorem part_kbb : scan (.fork initial deck) 15 f_kbb 3 120 1011 = true := by decide +kernel
theorem part_kbc : scan (.fork initial deck) 15 f_kbc 3 220 1012 = true := by decide +kernel
theorem part_kbda : scan (.fork initial deck) 14 f_kbda 4 320 10130 = true := by decide +kernel
theorem part_kbdg : scan (.fork initial deck) 14 f_kbdg 4 6320 10136 = true := by decide +kernel
theorem part_kbdh : scan (.fork initial deck) 14 f_kbdh 4 7320 10137 = true := by decide +kernel
theorem part_kbdj : scan (.fork initial deck) 14 f_kbdj 4 9320 10139 = true := by decide +kernel
theorem part_kbdk : scan (.fork initial deck) 14 f_kbdk 4 10320 10140 = true := by decide +kernel
theorem part_kbd : scan (.fork initial deck) 15 f_kbd 3 320 1013 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kbda
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbdg
  · apply takeCell
    · decide +kernel
    · exact part_kbdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbdj
  · apply takeCell
    · decide +kernel
    · exact part_kbdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kbe : scan (.fork initial deck) 15 f_kbe 3 420 1014 = true := by decide +kernel
theorem part_kbf : scan (.fork initial deck) 15 f_kbf 3 520 1015 = true := by decide +kernel
theorem part_kbgg : scan (.fork initial deck) 14 f_kbgg 4 6620 10166 = true := by decide +kernel
theorem part_kbgi : scan (.fork initial deck) 14 f_kbgi 4 8620 10168 = true := by decide +kernel
theorem part_kbgk : scan (.fork initial deck) 14 f_kbgk 4 10620 10170 = true := by decide +kernel
theorem part_kbgl : scan (.fork initial deck) 14 f_kbgl 4 11620 10171 = true := by decide +kernel
theorem part_kbgm : scan (.fork initial deck) 14 f_kbgm 4 12620 10172 = true := by decide +kernel
theorem part_kbg : scan (.fork initial deck) 15 f_kbg 3 620 1016 = true := by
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
    · exact part_kbgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbgk
  · apply takeCell
    · decide +kernel
    · exact part_kbgl
  · apply takeCell
    · decide +kernel
    · exact part_kbgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kbhg : scan (.fork initial deck) 14 f_kbhg 4 6720 10176 = true := by decide +kernel
theorem part_kbhh : scan (.fork initial deck) 14 f_kbhh 4 7720 10177 = true := by decide +kernel
theorem part_kbhi : scan (.fork initial deck) 14 f_kbhi 4 8720 10178 = true := by decide +kernel
theorem part_kbhj : scan (.fork initial deck) 14 f_kbhj 4 9720 10179 = true := by decide +kernel
theorem part_kbhk : scan (.fork initial deck) 14 f_kbhk 4 10720 10180 = true := by decide +kernel
theorem part_kbhl : scan (.fork initial deck) 14 f_kbhl 4 11720 10181 = true := by decide +kernel
theorem part_kbhm : scan (.fork initial deck) 14 f_kbhm 4 12720 10182 = true := by decide +kernel
theorem part_kbhp : scan (.fork initial deck) 14 f_kbhp 4 15720 10185 = true := by decide +kernel
theorem part_kbh : scan (.fork initial deck) 15 f_kbh 3 720 1017 = true := by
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
    · exact part_kbhg
  · apply takeCell
    · decide +kernel
    · exact part_kbhh
  · apply takeCell
    · decide +kernel
    · exact part_kbhi
  · apply takeCell
    · decide +kernel
    · exact part_kbhj
  · apply takeCell
    · decide +kernel
    · exact part_kbhk
  · apply takeCell
    · decide +kernel
    · exact part_kbhl
  · apply takeCell
    · decide +kernel
    · exact part_kbhm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbhp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kbii : scan (.fork initial deck) 14 f_kbii 4 8820 10188 = true := by decide +kernel
theorem part_kbij : scan (.fork initial deck) 14 f_kbij 4 9820 10189 = true := by decide +kernel
theorem part_kbik : scan (.fork initial deck) 14 f_kbik 4 10820 10190 = true := by decide +kernel
theorem part_kbil : scan (.fork initial deck) 14 f_kbil 4 11820 10191 = true := by decide +kernel
theorem part_kbim : scan (.fork initial deck) 14 f_kbim 4 12820 10192 = true := by decide +kernel
theorem part_kbin : scan (.fork initial deck) 14 f_kbin 4 13820 10193 = true := by decide +kernel
theorem part_kbiq : scan (.fork initial deck) 14 f_kbiq 4 16820 10196 = true := by decide +kernel
theorem part_kbi : scan (.fork initial deck) 15 f_kbi 3 820 1018 = true := by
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
    · exact part_kbii
  · apply takeCell
    · decide +kernel
    · exact part_kbij
  · apply takeCell
    · decide +kernel
    · exact part_kbik
  · apply takeCell
    · decide +kernel
    · exact part_kbil
  · apply takeCell
    · decide +kernel
    · exact part_kbim
  · apply takeCell
    · decide +kernel
    · exact part_kbin
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbiq
  · decide +kernel
  · decide +kernel

theorem part_kbj : scan (.fork initial deck) 15 f_kbj 3 920 1019 = true := by decide +kernel
theorem part_kbk : scan (.fork initial deck) 15 f_kbk 3 1020 1020 = true := by decide +kernel
theorem part_kbm : scan (.fork initial deck) 15 f_kbm 3 1220 1022 = true := by decide +kernel
theorem part_kbn : scan (.fork initial deck) 15 f_kbn 3 1320 1023 = true := by decide +kernel
theorem part_kbp : scan (.fork initial deck) 15 f_kbp 3 1520 1025 = true := by decide +kernel
theorem part_kbq : scan (.fork initial deck) 15 f_kbq 3 1620 1026 = true := by decide +kernel
theorem part_kbr : scan (.fork initial deck) 15 f_kbr 3 1720 1027 = true := by decide +kernel
theorem part_kb : scan (.fork initial deck) 16 f_kb 2 20 101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbb
  · apply takeCell
    · decide +kernel
    · exact part_kbc
  · apply takeCell
    · decide +kernel
    · exact part_kbd
  · apply takeCell
    · decide +kernel
    · exact part_kbe
  · apply takeCell
    · decide +kernel
    · exact part_kbf
  · apply takeCell
    · decide +kernel
    · exact part_kbg
  · apply takeCell
    · decide +kernel
    · exact part_kbh
  · apply takeCell
    · decide +kernel
    · exact part_kbi
  · apply takeCell
    · decide +kernel
    · exact part_kbj
  · apply takeCell
    · decide +kernel
    · exact part_kbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbm
  · apply takeCell
    · decide +kernel
    · exact part_kbn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kbp
  · apply takeCell
    · decide +kernel
    · exact part_kbq
  · apply takeCell
    · decide +kernel
    · exact part_kbr
  · decide +kernel

theorem part_kca : scan (.fork initial deck) 15 f_kca 3 30 1020 = true := by decide +kernel
theorem part_kccc : scan (.fork initial deck) 14 f_kccc 4 2230 10222 = true := by decide +kernel
theorem part_kcce : scan (.fork initial deck) 14 f_kcce 4 4230 10224 = true := by decide +kernel
theorem part_kccg : scan (.fork initial deck) 14 f_kccg 4 6230 10226 = true := by decide +kernel
theorem part_kcck : scan (.fork initial deck) 14 f_kcck 4 10230 10230 = true := by decide +kernel
theorem part_kccl : scan (.fork initial deck) 14 f_kccl 4 11230 10231 = true := by decide +kernel
theorem part_kccm : scan (.fork initial deck) 14 f_kccm 4 12230 10232 = true := by decide +kernel
theorem part_kccn : scan (.fork initial deck) 14 f_kccn 4 13230 10233 = true := by decide +kernel
theorem part_kccr : scan (.fork initial deck) 14 f_kccr 4 17230 10237 = true := by decide +kernel
theorem part_kccs : scan (.fork initial deck) 14 f_kccs 4 18230 10238 = true := by decide +kernel
theorem part_kcc : scan (.fork initial deck) 15 f_kcc 3 230 1022 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kccc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kccg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcck
  · apply takeCell
    · decide +kernel
    · exact part_kccl
  · apply takeCell
    · decide +kernel
    · exact part_kccm
  · apply takeCell
    · decide +kernel
    · exact part_kccn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kccr
  · apply takeCell
    · decide +kernel
    · exact part_kccs

theorem part_kcda : scan (.fork initial deck) 14 f_kcda 4 330 10230 = true := by decide +kernel
theorem part_kcdb : scan (.fork initial deck) 14 f_kcdb 4 1330 10231 = true := by decide +kernel
theorem part_kcdc : scan (.fork initial deck) 14 f_kcdc 4 2330 10232 = true := by decide +kernel
theorem part_kcdd : scan (.fork initial deck) 14 f_kcdd 4 3330 10233 = true := by decide +kernel
theorem part_kcde : scan (.fork initial deck) 14 f_kcde 4 4330 10234 = true := by decide +kernel
theorem part_kcdf : scan (.fork initial deck) 14 f_kcdf 4 5330 10235 = true := by decide +kernel
theorem part_kcdg : scan (.fork initial deck) 14 f_kcdg 4 6330 10236 = true := by decide +kernel
theorem part_kcdh : scan (.fork initial deck) 14 f_kcdh 4 7330 10237 = true := by decide +kernel
theorem part_kcdi : scan (.fork initial deck) 14 f_kcdi 4 8330 10238 = true := by decide +kernel
theorem part_kcdj : scan (.fork initial deck) 14 f_kcdj 4 9330 10239 = true := by decide +kernel
theorem part_kcdp : scan (.fork initial deck) 14 f_kcdp 4 15330 10245 = true := by decide +kernel
theorem part_kcdq : scan (.fork initial deck) 14 f_kcdq 4 16330 10246 = true := by decide +kernel
theorem part_kcd : scan (.fork initial deck) 15 f_kcd 3 330 1023 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcda
  · apply takeCell
    · decide +kernel
    · exact part_kcdb
  · apply takeCell
    · decide +kernel
    · exact part_kcdc
  · apply takeCell
    · decide +kernel
    · exact part_kcdd
  · apply takeCell
    · decide +kernel
    · exact part_kcde
  · apply takeCell
    · decide +kernel
    · exact part_kcdf
  · apply takeCell
    · decide +kernel
    · exact part_kcdg
  · apply takeCell
    · decide +kernel
    · exact part_kcdh
  · apply takeCell
    · decide +kernel
    · exact part_kcdi
  · apply takeCell
    · decide +kernel
    · exact part_kcdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcdp
  · apply takeCell
    · decide +kernel
    · exact part_kcdq
  · decide +kernel
  · decide +kernel

theorem part_kceb : scan (.fork initial deck) 14 f_kceb 4 1430 10241 = true := by decide +kernel
theorem part_kcec : scan (.fork initial deck) 14 f_kcec 4 2430 10242 = true := by decide +kernel
theorem part_kced : scan (.fork initial deck) 14 f_kced 4 3430 10243 = true := by decide +kernel
theorem part_kcee : scan (.fork initial deck) 14 f_kcee 4 4430 10244 = true := by decide +kernel
theorem part_kcef : scan (.fork initial deck) 14 f_kcef 4 5430 10245 = true := by decide +kernel
theorem part_kceh : scan (.fork initial deck) 14 f_kceh 4 7430 10247 = true := by decide +kernel
theorem part_kcem : scan (.fork initial deck) 14 f_kcem 4 12430 10252 = true := by decide +kernel
theorem part_kcen : scan (.fork initial deck) 14 f_kcen 4 13430 10253 = true := by decide +kernel
theorem part_kceo : scan (.fork initial deck) 14 f_kceo 4 14430 10254 = true := by decide +kernel
theorem part_kce : scan (.fork initial deck) 15 f_kce 3 430 1024 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kceb
  · apply takeCell
    · decide +kernel
    · exact part_kcec
  · apply takeCell
    · decide +kernel
    · exact part_kced
  · apply takeCell
    · decide +kernel
    · exact part_kcee
  · apply takeCell
    · decide +kernel
    · exact part_kcef
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kceh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcem
  · apply takeCell
    · decide +kernel
    · exact part_kcen
  · apply takeCell
    · decide +kernel
    · exact part_kceo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcfa : scan (.fork initial deck) 14 f_kcfa 4 530 10250 = true := by decide +kernel
theorem part_kcfb : scan (.fork initial deck) 14 f_kcfb 4 1530 10251 = true := by decide +kernel
theorem part_kcfc : scan (.fork initial deck) 14 f_kcfc 4 2530 10252 = true := by decide +kernel
theorem part_kcfdc : scan (.fork initial deck) 13 f_kcfdc 5 23530 102532 = true := by decide +kernel
theorem part_kcfdd : scan (.fork initial deck) 13 f_kcfdd 5 33530 102533 = true := by decide +kernel
theorem part_kcfdf : scan (.fork initial deck) 13 f_kcfdf 5 53530 102535 = true := by decide +kernel
theorem part_kcfdh : scan (.fork initial deck) 13 f_kcfdh 5 73530 102537 = true := by decide +kernel
theorem part_kcfd : scan (.fork initial deck) 14 f_kcfd 4 3530 10253 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcfdc
  · apply takeCell
    · decide +kernel
    · exact part_kcfdd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcfdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcfdh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcfe : scan (.fork initial deck) 14 f_kcfe 4 4530 10254 = true := by decide +kernel
theorem part_kcff : scan (.fork initial deck) 14 f_kcff 4 5530 10255 = true := by decide +kernel
theorem part_kcfh : scan (.fork initial deck) 14 f_kcfh 4 7530 10257 = true := by decide +kernel
theorem part_kcfi : scan (.fork initial deck) 14 f_kcfi 4 8530 10258 = true := by decide +kernel
theorem part_kcfj : scan (.fork initial deck) 14 f_kcfj 4 9530 10259 = true := by decide +kernel
theorem part_kcfk : scan (.fork initial deck) 14 f_kcfk 4 10530 10260 = true := by decide +kernel
theorem part_kcfl : scan (.fork initial deck) 14 f_kcfl 4 11530 10261 = true := by decide +kernel
theorem part_kcfm : scan (.fork initial deck) 14 f_kcfm 4 12530 10262 = true := by decide +kernel
theorem part_kcf : scan (.fork initial deck) 15 f_kcf 3 530 1025 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcfa
  · apply takeCell
    · decide +kernel
    · exact part_kcfb
  · apply takeCell
    · decide +kernel
    · exact part_kcfc
  · apply takeCell
    · decide +kernel
    · exact part_kcfd
  · apply takeCell
    · decide +kernel
    · exact part_kcfe
  · apply takeCell
    · decide +kernel
    · exact part_kcff
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcfh
  · apply takeCell
    · decide +kernel
    · exact part_kcfi
  · apply takeCell
    · decide +kernel
    · exact part_kcfj
  · apply takeCell
    · decide +kernel
    · exact part_kcfk
  · apply takeCell
    · decide +kernel
    · exact part_kcfl
  · apply takeCell
    · decide +kernel
    · exact part_kcfm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcgc : scan (.fork initial deck) 14 f_kcgc 4 2630 10262 = true := by decide +kernel
theorem part_kcgd : scan (.fork initial deck) 14 f_kcgd 4 3630 10263 = true := by decide +kernel
theorem part_kcge : scan (.fork initial deck) 14 f_kcge 4 4630 10264 = true := by decide +kernel
theorem part_kcgg : scan (.fork initial deck) 14 f_kcgg 4 6630 10266 = true := by decide +kernel
theorem part_kcgh : scan (.fork initial deck) 14 f_kcgh 4 7630 10267 = true := by decide +kernel
theorem part_kcgi : scan (.fork initial deck) 14 f_kcgi 4 8630 10268 = true := by decide +kernel
theorem part_kcgk : scan (.fork initial deck) 14 f_kcgk 4 10630 10270 = true := by decide +kernel
theorem part_kcgl : scan (.fork initial deck) 14 f_kcgl 4 11630 10271 = true := by decide +kernel
theorem part_kcgm : scan (.fork initial deck) 14 f_kcgm 4 12630 10272 = true := by decide +kernel
theorem part_kcgn : scan (.fork initial deck) 14 f_kcgn 4 13630 10273 = true := by decide +kernel
theorem part_kcg : scan (.fork initial deck) 15 f_kcg 3 630 1026 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcgc
  · apply takeCell
    · decide +kernel
    · exact part_kcgd
  · apply takeCell
    · decide +kernel
    · exact part_kcge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcgg
  · apply takeCell
    · decide +kernel
    · exact part_kcgh
  · apply takeCell
    · decide +kernel
    · exact part_kcgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcgk
  · apply takeCell
    · decide +kernel
    · exact part_kcgl
  · apply takeCell
    · decide +kernel
    · exact part_kcgm
  · apply takeCell
    · decide +kernel
    · exact part_kcgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kchg : scan (.fork initial deck) 14 f_kchg 4 6730 10276 = true := by decide +kernel
theorem part_kchh : scan (.fork initial deck) 14 f_kchh 4 7730 10277 = true := by decide +kernel
theorem part_kchj : scan (.fork initial deck) 14 f_kchj 4 9730 10279 = true := by decide +kernel
theorem part_kchk : scan (.fork initial deck) 14 f_kchk 4 10730 10280 = true := by decide +kernel
theorem part_kchl : scan (.fork initial deck) 14 f_kchl 4 11730 10281 = true := by decide +kernel
theorem part_kchq : scan (.fork initial deck) 14 f_kchq 4 16730 10286 = true := by decide +kernel
theorem part_kch : scan (.fork initial deck) 15 f_kch 3 730 1027 = true := by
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
    · exact part_kchg
  · apply takeCell
    · decide +kernel
    · exact part_kchh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kchj
  · apply takeCell
    · decide +kernel
    · exact part_kchk
  · apply takeCell
    · decide +kernel
    · exact part_kchl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kchq
  · decide +kernel
  · decide +kernel

theorem part_kcig : scan (.fork initial deck) 14 f_kcig 4 6830 10286 = true := by decide +kernel
theorem part_kcih : scan (.fork initial deck) 14 f_kcih 4 7830 10287 = true := by decide +kernel
theorem part_kcii : scan (.fork initial deck) 14 f_kcii 4 8830 10288 = true := by decide +kernel
theorem part_kcip : scan (.fork initial deck) 14 f_kcip 4 15830 10295 = true := by decide +kernel
theorem part_kci : scan (.fork initial deck) 15 f_kci 3 830 1028 = true := by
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
    · exact part_kcig
  · apply takeCell
    · decide +kernel
    · exact part_kcih
  · apply takeCell
    · decide +kernel
    · exact part_kcii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcj : scan (.fork initial deck) 15 f_kcj 3 930 1029 = true := by decide +kernel
theorem part_kcka : scan (.fork initial deck) 14 f_kcka 4 1030 10300 = true := by decide +kernel
theorem part_kckc : scan (.fork initial deck) 14 f_kckc 4 3030 10302 = true := by decide +kernel
theorem part_kcke : scan (.fork initial deck) 14 f_kcke 4 5030 10304 = true := by decide +kernel
theorem part_kckj : scan (.fork initial deck) 14 f_kckj 4 10030 10309 = true := by decide +kernel
theorem part_kckk : scan (.fork initial deck) 14 f_kckk 4 11030 10310 = true := by decide +kernel
theorem part_kckl : scan (.fork initial deck) 14 f_kckl 4 12030 10311 = true := by decide +kernel
theorem part_kckm : scan (.fork initial deck) 14 f_kckm 4 13030 10312 = true := by decide +kernel
theorem part_kcko : scan (.fork initial deck) 14 f_kcko 4 15030 10314 = true := by decide +kernel
theorem part_kckp : scan (.fork initial deck) 14 f_kckp 4 16030 10315 = true := by decide +kernel
theorem part_kckq : scan (.fork initial deck) 14 f_kckq 4 17030 10316 = true := by decide +kernel
theorem part_kckr : scan (.fork initial deck) 14 f_kckr 4 18030 10317 = true := by decide +kernel
theorem part_kcksa : scan (.fork initial deck) 13 f_kcksa 5 19030 103180 = true := by decide +kernel
theorem part_kcksc : scan (.fork initial deck) 13 f_kcksc 5 39030 103182 = true := by decide +kernel
theorem part_kcksg : scan (.fork initial deck) 13 f_kcksg 5 79030 103186 = true := by decide +kernel
theorem part_kcksi : scan (.fork initial deck) 13 f_kcksi 5 99030 103188 = true := by decide +kernel
theorem part_kcksk : scan (.fork initial deck) 13 f_kcksk 5 119030 103190 = true := by decide +kernel
theorem part_kcksm : scan (.fork initial deck) 13 f_kcksm 5 139030 103192 = true := by decide +kernel
theorem part_kcks : scan (.fork initial deck) 14 f_kcks 4 19030 10318 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcksa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcksc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcksg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcksi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcksk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcksm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kck : scan (.fork initial deck) 15 f_kck 3 1030 1030 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kckc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kckj
  · apply takeCell
    · decide +kernel
    · exact part_kckk
  · apply takeCell
    · decide +kernel
    · exact part_kckl
  · apply takeCell
    · decide +kernel
    · exact part_kckm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcko
  · apply takeCell
    · decide +kernel
    · exact part_kckp
  · apply takeCell
    · decide +kernel
    · exact part_kckq
  · apply takeCell
    · decide +kernel
    · exact part_kckr
  · apply takeCell
    · decide +kernel
    · exact part_kcks

theorem part_kcle : scan (.fork initial deck) 14 f_kcle 4 5130 10314 = true := by decide +kernel
theorem part_kclj : scan (.fork initial deck) 14 f_kclj 4 10130 10319 = true := by decide +kernel
theorem part_kclk : scan (.fork initial deck) 14 f_kclk 4 11130 10320 = true := by decide +kernel
theorem part_kcll : scan (.fork initial deck) 14 f_kcll 4 12130 10321 = true := by decide +kernel
theorem part_kclnj : scan (.fork initial deck) 13 f_kclnj 5 104130 103239 = true := by decide +kernel
theorem part_kclnl : scan (.fork initial deck) 13 f_kclnl 5 124130 103241 = true := by decide +kernel
theorem part_kclnm : scan (.fork initial deck) 13 f_kclnm 5 134130 103242 = true := by decide +kernel
theorem part_kclnn : scan (.fork initial deck) 13 f_kclnn 5 144130 103243 = true := by decide +kernel
theorem part_kcln : scan (.fork initial deck) 14 f_kcln 4 14130 10323 = true := by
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
    · exact part_kclnj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kclnl
  · apply takeCell
    · decide +kernel
    · exact part_kclnm
  · apply takeCell
    · decide +kernel
    · exact part_kclnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcloi : scan (.fork initial deck) 13 f_kcloi 5 95130 103248 = true := by decide +kernel
theorem part_kclol : scan (.fork initial deck) 13 f_kclol 5 125130 103251 = true := by decide +kernel
theorem part_kclom : scan (.fork initial deck) 13 f_kclom 5 135130 103252 = true := by decide +kernel
theorem part_kclon : scan (.fork initial deck) 13 f_kclon 5 145130 103253 = true := by decide +kernel
theorem part_kcloo : scan (.fork initial deck) 13 f_kcloo 5 155130 103254 = true := by decide +kernel
theorem part_kclo : scan (.fork initial deck) 14 f_kclo 4 15130 10324 = true := by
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
    · exact part_kcloi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kclol
  · apply takeCell
    · decide +kernel
    · exact part_kclom
  · apply takeCell
    · decide +kernel
    · exact part_kclon
  · apply takeCell
    · decide +kernel
    · exact part_kcloo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kclp : scan (.fork initial deck) 14 f_kclp 4 16130 10325 = true := by decide +kernel
theorem part_kclq : scan (.fork initial deck) 14 f_kclq 4 17130 10326 = true := by decide +kernel
theorem part_kclr : scan (.fork initial deck) 14 f_kclr 4 18130 10327 = true := by decide +kernel
theorem part_kcls : scan (.fork initial deck) 14 f_kcls 4 19130 10328 = true := by decide +kernel
theorem part_kcl : scan (.fork initial deck) 15 f_kcl 3 1130 1031 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcle
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kclj
  · apply takeCell
    · decide +kernel
    · exact part_kclk
  · apply takeCell
    · decide +kernel
    · exact part_kcll
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcln
  · apply takeCell
    · decide +kernel
    · exact part_kclo
  · apply takeCell
    · decide +kernel
    · exact part_kclp
  · apply takeCell
    · decide +kernel
    · exact part_kclq
  · apply takeCell
    · decide +kernel
    · exact part_kclr
  · apply takeCell
    · decide +kernel
    · exact part_kcls

theorem part_kcma : scan (.fork initial deck) 14 f_kcma 4 1230 10320 = true := by decide +kernel
theorem part_kcmb : scan (.fork initial deck) 14 f_kcmb 4 2230 10321 = true := by decide +kernel
theorem part_kcmc : scan (.fork initial deck) 14 f_kcmc 4 3230 10322 = true := by decide +kernel
theorem part_kcmea : scan (.fork initial deck) 13 f_kcmea 5 5230 103240 = true := by decide +kernel
theorem part_kcmec : scan (.fork initial deck) 13 f_kcmec 5 25230 103242 = true := by decide +kernel
theorem part_kcmed : scan (.fork initial deck) 13 f_kcmed 5 35230 103243 = true := by decide +kernel
theorem part_kcmee : scan (.fork initial deck) 13 f_kcmee 5 45230 103244 = true := by decide +kernel
theorem part_kcmef : scan (.fork initial deck) 13 f_kcmef 5 55230 103245 = true := by decide +kernel
theorem part_kcmel : scan (.fork initial deck) 13 f_kcmel 5 115230 103251 = true := by decide +kernel
theorem part_kcmem : scan (.fork initial deck) 13 f_kcmem 5 125230 103252 = true := by decide +kernel
theorem part_kcmen : scan (.fork initial deck) 13 f_kcmen 5 135230 103253 = true := by decide +kernel
theorem part_kcme : scan (.fork initial deck) 14 f_kcme 4 5230 10324 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcmea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmec
  · apply takeCell
    · decide +kernel
    · exact part_kcmed
  · apply takeCell
    · decide +kernel
    · exact part_kcmee
  · apply takeCell
    · decide +kernel
    · exact part_kcmef
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmel
  · apply takeCell
    · decide +kernel
    · exact part_kcmem
  · apply takeCell
    · decide +kernel
    · exact part_kcmen
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcmf : scan (.fork initial deck) 14 f_kcmf 4 6230 10325 = true := by decide +kernel
theorem part_kcmgg : scan (.fork initial deck) 13 f_kcmgg 5 67230 103266 = true := by decide +kernel
theorem part_kcmgi : scan (.fork initial deck) 13 f_kcmgi 5 87230 103268 = true := by decide +kernel
theorem part_kcmgq : scan (.fork initial deck) 13 f_kcmgq 5 167230 103276 = true := by decide +kernel
theorem part_kcmgs : scan (.fork initial deck) 13 f_kcmgs 5 187230 103278 = true := by decide +kernel
theorem part_kcmg : scan (.fork initial deck) 14 f_kcmg 4 7230 10326 = true := by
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
    · exact part_kcmgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmgq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmgs

theorem part_kcmi : scan (.fork initial deck) 14 f_kcmi 4 9230 10328 = true := by decide +kernel
theorem part_kcmj : scan (.fork initial deck) 14 f_kcmj 4 10230 10329 = true := by decide +kernel
theorem part_kcmk : scan (.fork initial deck) 14 f_kcmk 4 11230 10330 = true := by decide +kernel
theorem part_kcml : scan (.fork initial deck) 14 f_kcml 4 12230 10331 = true := by decide +kernel
theorem part_kcmm : scan (.fork initial deck) 14 f_kcmm 4 13230 10332 = true := by decide +kernel
theorem part_kcmn : scan (.fork initial deck) 14 f_kcmn 4 14230 10333 = true := by decide +kernel
theorem part_kcmo : scan (.fork initial deck) 14 f_kcmo 4 15230 10334 = true := by decide +kernel
theorem part_kcmq : scan (.fork initial deck) 14 f_kcmq 4 17230 10336 = true := by decide +kernel
theorem part_kcm : scan (.fork initial deck) 15 f_kcm 3 1230 1032 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcma
  · apply takeCell
    · decide +kernel
    · exact part_kcmb
  · apply takeCell
    · decide +kernel
    · exact part_kcmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcme
  · apply takeCell
    · decide +kernel
    · exact part_kcmf
  · apply takeCell
    · decide +kernel
    · exact part_kcmg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmi
  · apply takeCell
    · decide +kernel
    · exact part_kcmj
  · apply takeCell
    · decide +kernel
    · exact part_kcmk
  · apply takeCell
    · decide +kernel
    · exact part_kcml
  · apply takeCell
    · decide +kernel
    · exact part_kcmm
  · apply takeCell
    · decide +kernel
    · exact part_kcmn
  · apply takeCell
    · decide +kernel
    · exact part_kcmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcmq
  · decide +kernel
  · decide +kernel

theorem part_kcna : scan (.fork initial deck) 14 f_kcna 4 1330 10330 = true := by decide +kernel
theorem part_kcnb : scan (.fork initial deck) 14 f_kcnb 4 2330 10331 = true := by decide +kernel
theorem part_kcnc : scan (.fork initial deck) 14 f_kcnc 4 3330 10332 = true := by decide +kernel
theorem part_kcnj : scan (.fork initial deck) 14 f_kcnj 4 10330 10339 = true := by decide +kernel
theorem part_kcnr : scan (.fork initial deck) 14 f_kcnr 4 18330 10347 = true := by decide +kernel
theorem part_kcn : scan (.fork initial deck) 15 f_kcn 3 1330 1033 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcna
  · apply takeCell
    · decide +kernel
    · exact part_kcnb
  · apply takeCell
    · decide +kernel
    · exact part_kcnc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcnr
  · decide +kernel

theorem part_kcoa : scan (.fork initial deck) 14 f_kcoa 4 1430 10340 = true := by decide +kernel
theorem part_kcoc : scan (.fork initial deck) 14 f_kcoc 4 3430 10342 = true := by decide +kernel
theorem part_kcoe : scan (.fork initial deck) 14 f_kcoe 4 5430 10344 = true := by decide +kernel
theorem part_kcoi : scan (.fork initial deck) 14 f_kcoi 4 9430 10348 = true := by decide +kernel
theorem part_kcoj : scan (.fork initial deck) 14 f_kcoj 4 10430 10349 = true := by decide +kernel
theorem part_kcom : scan (.fork initial deck) 14 f_kcom 4 13430 10352 = true := by decide +kernel
theorem part_kcoo : scan (.fork initial deck) 14 f_kcoo 4 15430 10354 = true := by decide +kernel
theorem part_kcoq : scan (.fork initial deck) 14 f_kcoq 4 17430 10356 = true := by decide +kernel
theorem part_kcos : scan (.fork initial deck) 14 f_kcos 4 19430 10358 = true := by decide +kernel
theorem part_kco : scan (.fork initial deck) 15 f_kco 3 1430 1034 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcoa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcoc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcoe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcoi
  · apply takeCell
    · decide +kernel
    · exact part_kcoj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcos

theorem part_kcpc : scan (.fork initial deck) 14 f_kcpc 4 3530 10352 = true := by decide +kernel
theorem part_kcpd : scan (.fork initial deck) 14 f_kcpd 4 4530 10353 = true := by decide +kernel
theorem part_kcpj : scan (.fork initial deck) 14 f_kcpj 4 10530 10359 = true := by decide +kernel
theorem part_kcpk : scan (.fork initial deck) 14 f_kcpk 4 11530 10360 = true := by decide +kernel
theorem part_kcpl : scan (.fork initial deck) 14 f_kcpl 4 12530 10361 = true := by decide +kernel
theorem part_kcpm : scan (.fork initial deck) 14 f_kcpm 4 13530 10362 = true := by decide +kernel
theorem part_kcp : scan (.fork initial deck) 15 f_kcp 3 1530 1035 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcpc
  · apply takeCell
    · decide +kernel
    · exact part_kcpd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcpj
  · apply takeCell
    · decide +kernel
    · exact part_kcpk
  · apply takeCell
    · decide +kernel
    · exact part_kcpl
  · apply takeCell
    · decide +kernel
    · exact part_kcpm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kcqa : scan (.fork initial deck) 14 f_kcqa 4 1630 10360 = true := by decide +kernel
theorem part_kcqh : scan (.fork initial deck) 14 f_kcqh 4 8630 10367 = true := by decide +kernel
theorem part_kcql : scan (.fork initial deck) 14 f_kcql 4 12630 10371 = true := by decide +kernel
theorem part_kcqq : scan (.fork initial deck) 14 f_kcqq 4 17630 10376 = true := by decide +kernel
theorem part_kcq : scan (.fork initial deck) 15 f_kcq 3 1630 1036 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kcqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcqh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcql
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcqq
  · decide +kernel
  · decide +kernel

theorem part_kcs : scan (.fork initial deck) 15 f_kcs 3 1830 1038 = true := by decide +kernel
theorem part_kc : scan (.fork initial deck) 16 f_kc 2 30 102 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcc
  · apply takeCell
    · decide +kernel
    · exact part_kcd
  · apply takeCell
    · decide +kernel
    · exact part_kce
  · apply takeCell
    · decide +kernel
    · exact part_kcf
  · apply takeCell
    · decide +kernel
    · exact part_kcg
  · apply takeCell
    · decide +kernel
    · exact part_kch
  · apply takeCell
    · decide +kernel
    · exact part_kci
  · apply takeCell
    · decide +kernel
    · exact part_kcj
  · apply takeCell
    · decide +kernel
    · exact part_kck
  · apply takeCell
    · decide +kernel
    · exact part_kcl
  · apply takeCell
    · decide +kernel
    · exact part_kcm
  · apply takeCell
    · decide +kernel
    · exact part_kcn
  · apply takeCell
    · decide +kernel
    · exact part_kco
  · apply takeCell
    · decide +kernel
    · exact part_kcp
  · apply takeCell
    · decide +kernel
    · exact part_kcq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kcs

theorem part_kdab : scan (.fork initial deck) 14 f_kdab 4 1040 10301 = true := by decide +kernel
theorem part_kdaea : scan (.fork initial deck) 13 f_kdaea 5 4040 103040 = true := by decide +kernel
theorem part_kdaeb : scan (.fork initial deck) 13 f_kdaeb 5 14040 103041 = true := by decide +kernel
theorem part_kdaeh : scan (.fork initial deck) 13 f_kdaeh 5 74040 103047 = true := by decide +kernel
theorem part_kdaei : scan (.fork initial deck) 13 f_kdaei 5 84040 103048 = true := by decide +kernel
theorem part_kdaep : scan (.fork initial deck) 13 f_kdaep 5 154040 103055 = true := by decide +kernel
theorem part_kdaeq : scan (.fork initial deck) 13 f_kdaeq 5 164040 103056 = true := by decide +kernel
theorem part_kdae : scan (.fork initial deck) 14 f_kdae 4 4040 10304 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kdaea
  · apply takeCell
    · decide +kernel
    · exact part_kdaeb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdaeh
  · apply takeCell
    · decide +kernel
    · exact part_kdaei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdaep
  · apply takeCell
    · decide +kernel
    · exact part_kdaeq
  · decide +kernel
  · decide +kernel

theorem part_kdaf : scan (.fork initial deck) 14 f_kdaf 4 5040 10305 = true := by decide +kernel
theorem part_kdag : scan (.fork initial deck) 14 f_kdag 4 6040 10306 = true := by decide +kernel
theorem part_kdah : scan (.fork initial deck) 14 f_kdah 4 7040 10307 = true := by decide +kernel
theorem part_kdaj : scan (.fork initial deck) 14 f_kdaj 4 9040 10309 = true := by decide +kernel
theorem part_kdam : scan (.fork initial deck) 14 f_kdam 4 12040 10312 = true := by decide +kernel
theorem part_kdan : scan (.fork initial deck) 14 f_kdan 4 13040 10313 = true := by decide +kernel
theorem part_kdao : scan (.fork initial deck) 14 f_kdao 4 14040 10314 = true := by decide +kernel
theorem part_kda : scan (.fork initial deck) 15 f_kda 3 40 1030 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdab
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdae
  · apply takeCell
    · decide +kernel
    · exact part_kdaf
  · apply takeCell
    · decide +kernel
    · exact part_kdag
  · apply takeCell
    · decide +kernel
    · exact part_kdah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdaj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdam
  · apply takeCell
    · decide +kernel
    · exact part_kdan
  · apply takeCell
    · decide +kernel
    · exact part_kdao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdbb : scan (.fork initial deck) 14 f_kdbb 4 1140 10311 = true := by decide +kernel
theorem part_kdbc : scan (.fork initial deck) 14 f_kdbc 4 2140 10312 = true := by decide +kernel
theorem part_kdbj : scan (.fork initial deck) 14 f_kdbj 4 9140 10319 = true := by decide +kernel
theorem part_kdbk : scan (.fork initial deck) 14 f_kdbk 4 10140 10320 = true := by decide +kernel
theorem part_kdbm : scan (.fork initial deck) 14 f_kdbm 4 12140 10322 = true := by decide +kernel
theorem part_kdbs : scan (.fork initial deck) 14 f_kdbs 4 18140 10328 = true := by decide +kernel
theorem part_kdb : scan (.fork initial deck) 15 f_kdb 3 140 1031 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdbb
  · apply takeCell
    · decide +kernel
    · exact part_kdbc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdbj
  · apply takeCell
    · decide +kernel
    · exact part_kdbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdbm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdbs

theorem part_kdc : scan (.fork initial deck) 15 f_kdc 3 240 1032 = true := by decide +kernel
theorem part_kdda : scan (.fork initial deck) 14 f_kdda 4 340 10330 = true := by decide +kernel
theorem part_kdde : scan (.fork initial deck) 14 f_kdde 4 4340 10334 = true := by decide +kernel
theorem part_kddf : scan (.fork initial deck) 14 f_kddf 4 5340 10335 = true := by decide +kernel
theorem part_kddg : scan (.fork initial deck) 14 f_kddg 4 6340 10336 = true := by decide +kernel
theorem part_kddj : scan (.fork initial deck) 14 f_kddj 4 9340 10339 = true := by decide +kernel
theorem part_kddm : scan (.fork initial deck) 14 f_kddm 4 12340 10342 = true := by decide +kernel
theorem part_kddp : scan (.fork initial deck) 14 f_kddp 4 15340 10345 = true := by decide +kernel
theorem part_kdd : scan (.fork initial deck) 15 f_kdd 3 340 1033 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kdda
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdde
  · apply takeCell
    · decide +kernel
    · exact part_kddf
  · apply takeCell
    · decide +kernel
    · exact part_kddg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kddj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kddm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kddp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdea : scan (.fork initial deck) 14 f_kdea 4 440 10340 = true := by decide +kernel
theorem part_kdeb : scan (.fork initial deck) 14 f_kdeb 4 1440 10341 = true := by decide +kernel
theorem part_kdec : scan (.fork initial deck) 14 f_kdec 4 2440 10342 = true := by decide +kernel
theorem part_kded : scan (.fork initial deck) 14 f_kded 4 3440 10343 = true := by decide +kernel
theorem part_kde : scan (.fork initial deck) 15 f_kde 3 440 1034 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kdea
  · apply takeCell
    · decide +kernel
    · exact part_kdeb
  · apply takeCell
    · decide +kernel
    · exact part_kdec
  · apply takeCell
    · decide +kernel
    · exact part_kded
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdf : scan (.fork initial deck) 15 f_kdf 3 540 1035 = true := by decide +kernel
theorem part_kdgb : scan (.fork initial deck) 14 f_kdgb 4 1640 10361 = true := by decide +kernel
theorem part_kdgd : scan (.fork initial deck) 14 f_kdgd 4 3640 10363 = true := by decide +kernel
theorem part_kdgi : scan (.fork initial deck) 14 f_kdgi 4 8640 10368 = true := by decide +kernel
theorem part_kdgj : scan (.fork initial deck) 14 f_kdgj 4 9640 10369 = true := by decide +kernel
theorem part_kdgk : scan (.fork initial deck) 14 f_kdgk 4 10640 10370 = true := by decide +kernel
theorem part_kdgl : scan (.fork initial deck) 14 f_kdgl 4 11640 10371 = true := by decide +kernel
theorem part_kdg : scan (.fork initial deck) 15 f_kdg 3 640 1036 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdgb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdgd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdgi
  · apply takeCell
    · decide +kernel
    · exact part_kdgj
  · apply takeCell
    · decide +kernel
    · exact part_kdgk
  · apply takeCell
    · decide +kernel
    · exact part_kdgl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdhg : scan (.fork initial deck) 14 f_kdhg 4 6740 10376 = true := by decide +kernel
theorem part_kdhh : scan (.fork initial deck) 14 f_kdhh 4 7740 10377 = true := by decide +kernel
theorem part_kdhk : scan (.fork initial deck) 14 f_kdhk 4 10740 10380 = true := by decide +kernel
theorem part_kdhm : scan (.fork initial deck) 14 f_kdhm 4 12740 10382 = true := by decide +kernel
theorem part_kdhp : scan (.fork initial deck) 14 f_kdhp 4 15740 10385 = true := by decide +kernel
theorem part_kdh : scan (.fork initial deck) 15 f_kdh 3 740 1037 = true := by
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
    · exact part_kdhg
  · apply takeCell
    · decide +kernel
    · exact part_kdhh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdhm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdhp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdid : scan (.fork initial deck) 14 f_kdid 4 3840 10383 = true := by decide +kernel
theorem part_kdie : scan (.fork initial deck) 14 f_kdie 4 4840 10384 = true := by decide +kernel
theorem part_kdif : scan (.fork initial deck) 14 f_kdif 4 5840 10385 = true := by decide +kernel
theorem part_kdik : scan (.fork initial deck) 14 f_kdik 4 10840 10390 = true := by decide +kernel
theorem part_kdil : scan (.fork initial deck) 14 f_kdil 4 11840 10391 = true := by decide +kernel
theorem part_kdimh : scan (.fork initial deck) 13 f_kdimh 5 82840 103927 = true := by decide +kernel
theorem part_kdimi : scan (.fork initial deck) 13 f_kdimi 5 92840 103928 = true := by decide +kernel
theorem part_kdimj : scan (.fork initial deck) 13 f_kdimj 5 102840 103929 = true := by decide +kernel
theorem part_kdimq : scan (.fork initial deck) 13 f_kdimq 5 172840 103936 = true := by decide +kernel
theorem part_kdimr : scan (.fork initial deck) 13 f_kdimr 5 182840 103937 = true := by decide +kernel
theorem part_kdim : scan (.fork initial deck) 14 f_kdim 4 12840 10392 = true := by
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
    · exact part_kdimh
  · apply takeCell
    · decide +kernel
    · exact part_kdimi
  · apply takeCell
    · decide +kernel
    · exact part_kdimj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdimq
  · apply takeCell
    · decide +kernel
    · exact part_kdimr
  · decide +kernel

theorem part_kdin : scan (.fork initial deck) 14 f_kdin 4 13840 10393 = true := by decide +kernel
theorem part_kdi : scan (.fork initial deck) 15 f_kdi 3 840 1038 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdid
  · apply takeCell
    · decide +kernel
    · exact part_kdie
  · apply takeCell
    · decide +kernel
    · exact part_kdif
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdik
  · apply takeCell
    · decide +kernel
    · exact part_kdil
  · apply takeCell
    · decide +kernel
    · exact part_kdim
  · apply takeCell
    · decide +kernel
    · exact part_kdin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdja : scan (.fork initial deck) 14 f_kdja 4 940 10390 = true := by decide +kernel
theorem part_kdjc : scan (.fork initial deck) 14 f_kdjc 4 2940 10392 = true := by decide +kernel
theorem part_kdje : scan (.fork initial deck) 14 f_kdje 4 4940 10394 = true := by decide +kernel
theorem part_kdjg : scan (.fork initial deck) 14 f_kdjg 4 6940 10396 = true := by decide +kernel
theorem part_kdjh : scan (.fork initial deck) 14 f_kdjh 4 7940 10397 = true := by decide +kernel
theorem part_kdjj : scan (.fork initial deck) 14 f_kdjj 4 9940 10399 = true := by decide +kernel
theorem part_kdjkd : scan (.fork initial deck) 13 f_kdjkd 5 40940 104003 = true := by decide +kernel
theorem part_kdjkj : scan (.fork initial deck) 13 f_kdjkj 5 100940 104009 = true := by decide +kernel
theorem part_kdjkk : scan (.fork initial deck) 13 f_kdjkk 5 110940 104010 = true := by decide +kernel
theorem part_kdjkl : scan (.fork initial deck) 13 f_kdjkl 5 120940 104011 = true := by decide +kernel
theorem part_kdjkm : scan (.fork initial deck) 13 f_kdjkm 5 130940 104012 = true := by decide +kernel
theorem part_kdjko : scan (.fork initial deck) 13 f_kdjko 5 150940 104014 = true := by decide +kernel
theorem part_kdjk : scan (.fork initial deck) 14 f_kdjk 4 10940 10400 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjkd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjkj
  · apply takeCell
    · decide +kernel
    · exact part_kdjkk
  · apply takeCell
    · decide +kernel
    · exact part_kdjkl
  · apply takeCell
    · decide +kernel
    · exact part_kdjkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdjlf : scan (.fork initial deck) 13 f_kdjlf 5 61940 104015 = true := by decide +kernel
theorem part_kdjli : scan (.fork initial deck) 13 f_kdjli 5 91940 104018 = true := by decide +kernel
theorem part_kdjlj : scan (.fork initial deck) 13 f_kdjlj 5 101940 104019 = true := by decide +kernel
theorem part_kdjlk : scan (.fork initial deck) 13 f_kdjlk 5 111940 104020 = true := by decide +kernel
theorem part_kdjll : scan (.fork initial deck) 13 f_kdjll 5 121940 104021 = true := by decide +kernel
theorem part_kdjlm : scan (.fork initial deck) 13 f_kdjlm 5 131940 104022 = true := by decide +kernel
theorem part_kdjl : scan (.fork initial deck) 14 f_kdjl 4 11940 10401 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjlf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjli
  · apply takeCell
    · decide +kernel
    · exact part_kdjlj
  · apply takeCell
    · decide +kernel
    · exact part_kdjlk
  · apply takeCell
    · decide +kernel
    · exact part_kdjll
  · apply takeCell
    · decide +kernel
    · exact part_kdjlm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdjp : scan (.fork initial deck) 14 f_kdjp 4 15940 10405 = true := by decide +kernel
theorem part_kdj : scan (.fork initial deck) 15 f_kdj 3 940 1039 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kdja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjg
  · apply takeCell
    · decide +kernel
    · exact part_kdjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjj
  · apply takeCell
    · decide +kernel
    · exact part_kdjk
  · apply takeCell
    · decide +kernel
    · exact part_kdjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdkf : scan (.fork initial deck) 14 f_kdkf 4 6040 10405 = true := by decide +kernel
theorem part_kdkj : scan (.fork initial deck) 14 f_kdkj 4 10040 10409 = true := by decide +kernel
theorem part_kdkk : scan (.fork initial deck) 14 f_kdkk 4 11040 10410 = true := by decide +kernel
theorem part_kdkl : scan (.fork initial deck) 14 f_kdkl 4 12040 10411 = true := by decide +kernel
theorem part_kdkm : scan (.fork initial deck) 14 f_kdkm 4 13040 10412 = true := by decide +kernel
theorem part_kdkn : scan (.fork initial deck) 14 f_kdkn 4 14040 10413 = true := by decide +kernel
theorem part_kdko : scan (.fork initial deck) 14 f_kdko 4 15040 10414 = true := by decide +kernel
theorem part_kdkp : scan (.fork initial deck) 14 f_kdkp 4 16040 10415 = true := by decide +kernel
theorem part_kdkq : scan (.fork initial deck) 14 f_kdkq 4 17040 10416 = true := by decide +kernel
theorem part_kdk : scan (.fork initial deck) 15 f_kdk 3 1040 1040 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdkf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdkj
  · apply takeCell
    · decide +kernel
    · exact part_kdkk
  · apply takeCell
    · decide +kernel
    · exact part_kdkl
  · apply takeCell
    · decide +kernel
    · exact part_kdkm
  · apply takeCell
    · decide +kernel
    · exact part_kdkn
  · apply takeCell
    · decide +kernel
    · exact part_kdko
  · apply takeCell
    · decide +kernel
    · exact part_kdkp
  · apply takeCell
    · decide +kernel
    · exact part_kdkq
  · decide +kernel
  · decide +kernel

theorem part_kdla : scan (.fork initial deck) 14 f_kdla 4 1140 10410 = true := by decide +kernel
theorem part_kdlf : scan (.fork initial deck) 14 f_kdlf 4 6140 10415 = true := by decide +kernel
theorem part_kdli : scan (.fork initial deck) 14 f_kdli 4 9140 10418 = true := by decide +kernel
theorem part_kdlj : scan (.fork initial deck) 14 f_kdlj 4 10140 10419 = true := by decide +kernel
theorem part_kdlk : scan (.fork initial deck) 14 f_kdlk 4 11140 10420 = true := by decide +kernel
theorem part_kdll : scan (.fork initial deck) 14 f_kdll 4 12140 10421 = true := by decide +kernel
theorem part_kdlm : scan (.fork initial deck) 14 f_kdlm 4 13140 10422 = true := by decide +kernel
theorem part_kdlo : scan (.fork initial deck) 14 f_kdlo 4 15140 10424 = true := by decide +kernel
theorem part_kdlp : scan (.fork initial deck) 14 f_kdlp 4 16140 10425 = true := by decide +kernel
theorem part_kdlr : scan (.fork initial deck) 14 f_kdlr 4 18140 10427 = true := by decide +kernel
theorem part_kdl : scan (.fork initial deck) 15 f_kdl 3 1140 1041 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kdla
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdlf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdli
  · apply takeCell
    · decide +kernel
    · exact part_kdlj
  · apply takeCell
    · decide +kernel
    · exact part_kdlk
  · apply takeCell
    · decide +kernel
    · exact part_kdll
  · apply takeCell
    · decide +kernel
    · exact part_kdlm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdlo
  · apply takeCell
    · decide +kernel
    · exact part_kdlp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdlr
  · decide +kernel

theorem part_kdmj : scan (.fork initial deck) 14 f_kdmj 4 10240 10429 = true := by decide +kernel
theorem part_kdmk : scan (.fork initial deck) 14 f_kdmk 4 11240 10430 = true := by decide +kernel
theorem part_kdml : scan (.fork initial deck) 14 f_kdml 4 12240 10431 = true := by decide +kernel
theorem part_kdmm : scan (.fork initial deck) 14 f_kdmm 4 13240 10432 = true := by decide +kernel
theorem part_kdmn : scan (.fork initial deck) 14 f_kdmn 4 14240 10433 = true := by decide +kernel
theorem part_kdmo : scan (.fork initial deck) 14 f_kdmo 4 15240 10434 = true := by decide +kernel
theorem part_kdmp : scan (.fork initial deck) 14 f_kdmp 4 16240 10435 = true := by decide +kernel
theorem part_kdmq : scan (.fork initial deck) 14 f_kdmq 4 17240 10436 = true := by decide +kernel
theorem part_kdm : scan (.fork initial deck) 15 f_kdm 3 1240 1042 = true := by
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
    · exact part_kdmj
  · apply takeCell
    · decide +kernel
    · exact part_kdmk
  · apply takeCell
    · decide +kernel
    · exact part_kdml
  · apply takeCell
    · decide +kernel
    · exact part_kdmm
  · apply takeCell
    · decide +kernel
    · exact part_kdmn
  · apply takeCell
    · decide +kernel
    · exact part_kdmo
  · apply takeCell
    · decide +kernel
    · exact part_kdmp
  · apply takeCell
    · decide +kernel
    · exact part_kdmq
  · decide +kernel
  · decide +kernel

theorem part_kdn : scan (.fork initial deck) 15 f_kdn 3 1340 1043 = true := by decide +kernel
theorem part_kdo : scan (.fork initial deck) 15 f_kdo 3 1440 1044 = true := by decide +kernel
theorem part_kdp : scan (.fork initial deck) 15 f_kdp 3 1540 1045 = true := by decide +kernel
theorem part_kdqd : scan (.fork initial deck) 14 f_kdqd 4 4640 10463 = true := by decide +kernel
theorem part_kdqe : scan (.fork initial deck) 14 f_kdqe 4 5640 10464 = true := by decide +kernel
theorem part_kdqf : scan (.fork initial deck) 14 f_kdqf 4 6640 10465 = true := by decide +kernel
theorem part_kdqg : scan (.fork initial deck) 14 f_kdqg 4 7640 10466 = true := by decide +kernel
theorem part_kdqj : scan (.fork initial deck) 14 f_kdqj 4 10640 10469 = true := by decide +kernel
theorem part_kdqm : scan (.fork initial deck) 14 f_kdqm 4 13640 10472 = true := by decide +kernel
theorem part_kdq : scan (.fork initial deck) 15 f_kdq 3 1640 1046 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdqd
  · apply takeCell
    · decide +kernel
    · exact part_kdqe
  · apply takeCell
    · decide +kernel
    · exact part_kdqf
  · apply takeCell
    · decide +kernel
    · exact part_kdqg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdqj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kdrj : scan (.fork initial deck) 14 f_kdrj 4 10740 10479 = true := by decide +kernel
theorem part_kdrm : scan (.fork initial deck) 14 f_kdrm 4 13740 10482 = true := by decide +kernel
theorem part_kdr : scan (.fork initial deck) 15 f_kdr 3 1740 1047 = true := by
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
    · exact part_kdrj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kdrm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kd : scan (.fork initial deck) 16 f_kd 2 40 103 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kda
  · apply takeCell
    · decide +kernel
    · exact part_kdb
  · apply takeCell
    · decide +kernel
    · exact part_kdc
  · apply takeCell
    · decide +kernel
    · exact part_kdd
  · apply takeCell
    · decide +kernel
    · exact part_kde
  · apply takeCell
    · decide +kernel
    · exact part_kdf
  · apply takeCell
    · decide +kernel
    · exact part_kdg
  · apply takeCell
    · decide +kernel
    · exact part_kdh
  · apply takeCell
    · decide +kernel
    · exact part_kdi
  · apply takeCell
    · decide +kernel
    · exact part_kdj
  · apply takeCell
    · decide +kernel
    · exact part_kdk
  · apply takeCell
    · decide +kernel
    · exact part_kdl
  · apply takeCell
    · decide +kernel
    · exact part_kdm
  · apply takeCell
    · decide +kernel
    · exact part_kdn
  · apply takeCell
    · decide +kernel
    · exact part_kdo
  · apply takeCell
    · decide +kernel
    · exact part_kdp
  · apply takeCell
    · decide +kernel
    · exact part_kdq
  · apply takeCell
    · decide +kernel
    · exact part_kdr
  · decide +kernel

theorem part_kea : scan (.fork initial deck) 15 f_kea 3 50 1040 = true := by decide +kernel
theorem part_keca : scan (.fork initial deck) 14 f_keca 4 250 10420 = true := by decide +kernel
theorem part_kecc : scan (.fork initial deck) 14 f_kecc 4 2250 10422 = true := by decide +kernel
theorem part_kece : scan (.fork initial deck) 14 f_kece 4 4250 10424 = true := by decide +kernel
theorem part_kecm : scan (.fork initial deck) 14 f_kecm 4 12250 10432 = true := by decide +kernel
theorem part_kecq : scan (.fork initial deck) 14 f_kecq 4 16250 10436 = true := by decide +kernel
theorem part_kecs : scan (.fork initial deck) 14 f_kecs 4 18250 10438 = true := by decide +kernel
theorem part_kec : scan (.fork initial deck) 15 f_kec 3 250 1042 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_keca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kecc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kece
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kecm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kecq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kecs

theorem part_keec : scan (.fork initial deck) 14 f_keec 4 2450 10442 = true := by decide +kernel
theorem part_keel : scan (.fork initial deck) 14 f_keel 4 11450 10451 = true := by decide +kernel
theorem part_keem : scan (.fork initial deck) 14 f_keem 4 12450 10452 = true := by decide +kernel
theorem part_keen : scan (.fork initial deck) 14 f_keen 4 13450 10453 = true := by decide +kernel
theorem part_keeo : scan (.fork initial deck) 14 f_keeo 4 14450 10454 = true := by decide +kernel
theorem part_keep : scan (.fork initial deck) 14 f_keep 4 15450 10455 = true := by decide +kernel
theorem part_kees : scan (.fork initial deck) 14 f_kees 4 18450 10458 = true := by decide +kernel
theorem part_kee : scan (.fork initial deck) 15 f_kee 3 450 1044 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keec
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
    · exact part_keel
  · apply takeCell
    · decide +kernel
    · exact part_keem
  · apply takeCell
    · decide +kernel
    · exact part_keen
  · apply takeCell
    · decide +kernel
    · exact part_keeo
  · apply takeCell
    · decide +kernel
    · exact part_keep
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kees

theorem part_kefa : scan (.fork initial deck) 14 f_kefa 4 550 10450 = true := by decide +kernel
theorem part_kefb : scan (.fork initial deck) 14 f_kefb 4 1550 10451 = true := by decide +kernel
theorem part_kefd : scan (.fork initial deck) 14 f_kefd 4 3550 10453 = true := by decide +kernel
theorem part_kefe : scan (.fork initial deck) 14 f_kefe 4 4550 10454 = true := by decide +kernel
theorem part_keff : scan (.fork initial deck) 14 f_keff 4 5550 10455 = true := by decide +kernel
theorem part_kefg : scan (.fork initial deck) 14 f_kefg 4 6550 10456 = true := by decide +kernel
theorem part_kefh : scan (.fork initial deck) 14 f_kefh 4 7550 10457 = true := by decide +kernel
theorem part_kefj : scan (.fork initial deck) 14 f_kefj 4 9550 10459 = true := by decide +kernel
theorem part_kef : scan (.fork initial deck) 15 f_kef 3 550 1045 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kefa
  · apply takeCell
    · decide +kernel
    · exact part_kefb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kefd
  · apply takeCell
    · decide +kernel
    · exact part_kefe
  · apply takeCell
    · decide +kernel
    · exact part_keff
  · apply takeCell
    · decide +kernel
    · exact part_kefg
  · apply takeCell
    · decide +kernel
    · exact part_kefh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kefj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kega : scan (.fork initial deck) 14 f_kega 4 650 10460 = true := by decide +kernel
theorem part_kegc : scan (.fork initial deck) 14 f_kegc 4 2650 10462 = true := by decide +kernel
theorem part_kegd : scan (.fork initial deck) 14 f_kegd 4 3650 10463 = true := by decide +kernel
theorem part_kege : scan (.fork initial deck) 14 f_kege 4 4650 10464 = true := by decide +kernel
theorem part_kegf : scan (.fork initial deck) 14 f_kegf 4 5650 10465 = true := by decide +kernel
theorem part_kegg : scan (.fork initial deck) 14 f_kegg 4 6650 10466 = true := by decide +kernel
theorem part_kegh : scan (.fork initial deck) 14 f_kegh 4 7650 10467 = true := by decide +kernel
theorem part_kegi : scan (.fork initial deck) 14 f_kegi 4 8650 10468 = true := by decide +kernel
theorem part_kegj : scan (.fork initial deck) 14 f_kegj 4 9650 10469 = true := by decide +kernel
theorem part_kegk : scan (.fork initial deck) 14 f_kegk 4 10650 10470 = true := by decide +kernel
theorem part_kegn : scan (.fork initial deck) 14 f_kegn 4 13650 10473 = true := by decide +kernel
theorem part_kego : scan (.fork initial deck) 14 f_kego 4 14650 10474 = true := by decide +kernel
theorem part_kegq : scan (.fork initial deck) 14 f_kegq 4 16650 10476 = true := by decide +kernel
theorem part_kegr : scan (.fork initial deck) 14 f_kegr 4 17650 10477 = true := by decide +kernel
theorem part_kegs : scan (.fork initial deck) 14 f_kegs 4 18650 10478 = true := by decide +kernel
theorem part_keg : scan (.fork initial deck) 15 f_keg 3 650 1046 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kega
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kegc
  · apply takeCell
    · decide +kernel
    · exact part_kegd
  · apply takeCell
    · decide +kernel
    · exact part_kege
  · apply takeCell
    · decide +kernel
    · exact part_kegf
  · apply takeCell
    · decide +kernel
    · exact part_kegg
  · apply takeCell
    · decide +kernel
    · exact part_kegh
  · apply takeCell
    · decide +kernel
    · exact part_kegi
  · apply takeCell
    · decide +kernel
    · exact part_kegj
  · apply takeCell
    · decide +kernel
    · exact part_kegk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kegn
  · apply takeCell
    · decide +kernel
    · exact part_kego
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kegq
  · apply takeCell
    · decide +kernel
    · exact part_kegr
  · apply takeCell
    · decide +kernel
    · exact part_kegs

theorem part_kehb : scan (.fork initial deck) 14 f_kehb 4 1750 10471 = true := by decide +kernel
theorem part_kehc : scan (.fork initial deck) 14 f_kehc 4 2750 10472 = true := by decide +kernel
theorem part_kehd : scan (.fork initial deck) 14 f_kehd 4 3750 10473 = true := by decide +kernel
theorem part_keheh : scan (.fork initial deck) 13 f_keheh 5 74750 104747 = true := by decide +kernel
theorem part_kehei : scan (.fork initial deck) 13 f_kehei 5 84750 104748 = true := by decide +kernel
theorem part_kehej : scan (.fork initial deck) 13 f_kehej 5 94750 104749 = true := by decide +kernel
theorem part_kehek : scan (.fork initial deck) 13 f_kehek 5 104750 104750 = true := by decide +kernel
theorem part_keheq : scan (.fork initial deck) 13 f_keheq 5 164750 104756 = true := by decide +kernel
theorem part_kehe : scan (.fork initial deck) 14 f_kehe 4 4750 10474 = true := by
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
    · exact part_keheh
  · apply takeCell
    · decide +kernel
    · exact part_kehei
  · apply takeCell
    · decide +kernel
    · exact part_kehej
  · apply takeCell
    · decide +kernel
    · exact part_kehek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keheq
  · decide +kernel
  · decide +kernel

theorem part_kehff : scan (.fork initial deck) 13 f_kehff 5 55750 104755 = true := by decide +kernel
theorem part_kehfg : scan (.fork initial deck) 13 f_kehfg 5 65750 104756 = true := by decide +kernel
theorem part_kehfh : scan (.fork initial deck) 13 f_kehfh 5 75750 104757 = true := by decide +kernel
theorem part_kehfl : scan (.fork initial deck) 13 f_kehfl 5 115750 104761 = true := by decide +kernel
theorem part_kehf : scan (.fork initial deck) 14 f_kehf 4 5750 10475 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kehff
  · apply takeCell
    · decide +kernel
    · exact part_kehfg
  · apply takeCell
    · decide +kernel
    · exact part_kehfh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kehfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kehg : scan (.fork initial deck) 14 f_kehg 4 6750 10476 = true := by decide +kernel
theorem part_kehh : scan (.fork initial deck) 14 f_kehh 4 7750 10477 = true := by decide +kernel
theorem part_kehi : scan (.fork initial deck) 14 f_kehi 4 8750 10478 = true := by decide +kernel
theorem part_kehj : scan (.fork initial deck) 14 f_kehj 4 9750 10479 = true := by decide +kernel
theorem part_kehk : scan (.fork initial deck) 14 f_kehk 4 10750 10480 = true := by decide +kernel
theorem part_kehl : scan (.fork initial deck) 14 f_kehl 4 11750 10481 = true := by decide +kernel
theorem part_kehm : scan (.fork initial deck) 14 f_kehm 4 12750 10482 = true := by decide +kernel
theorem part_kehn : scan (.fork initial deck) 14 f_kehn 4 13750 10483 = true := by decide +kernel
theorem part_keho : scan (.fork initial deck) 14 f_keho 4 14750 10484 = true := by decide +kernel
theorem part_keh : scan (.fork initial deck) 15 f_keh 3 750 1047 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kehb
  · apply takeCell
    · decide +kernel
    · exact part_kehc
  · apply takeCell
    · decide +kernel
    · exact part_kehd
  · apply takeCell
    · decide +kernel
    · exact part_kehe
  · apply takeCell
    · decide +kernel
    · exact part_kehf
  · apply takeCell
    · decide +kernel
    · exact part_kehg
  · apply takeCell
    · decide +kernel
    · exact part_kehh
  · apply takeCell
    · decide +kernel
    · exact part_kehi
  · apply takeCell
    · decide +kernel
    · exact part_kehj
  · apply takeCell
    · decide +kernel
    · exact part_kehk
  · apply takeCell
    · decide +kernel
    · exact part_kehl
  · apply takeCell
    · decide +kernel
    · exact part_kehm
  · apply takeCell
    · decide +kernel
    · exact part_kehn
  · apply takeCell
    · decide +kernel
    · exact part_keho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_keia : scan (.fork initial deck) 14 f_keia 4 850 10480 = true := by decide +kernel
theorem part_keib : scan (.fork initial deck) 14 f_keib 4 1850 10481 = true := by decide +kernel
theorem part_keic : scan (.fork initial deck) 14 f_keic 4 2850 10482 = true := by decide +kernel
theorem part_keid : scan (.fork initial deck) 14 f_keid 4 3850 10483 = true := by decide +kernel
theorem part_keie : scan (.fork initial deck) 14 f_keie 4 4850 10484 = true := by decide +kernel
theorem part_keif : scan (.fork initial deck) 14 f_keif 4 5850 10485 = true := by decide +kernel
theorem part_keig : scan (.fork initial deck) 14 f_keig 4 6850 10486 = true := by decide +kernel
theorem part_keih : scan (.fork initial deck) 14 f_keih 4 7850 10487 = true := by decide +kernel
theorem part_keii : scan (.fork initial deck) 14 f_keii 4 8850 10488 = true := by decide +kernel
theorem part_keij : scan (.fork initial deck) 14 f_keij 4 9850 10489 = true := by decide +kernel
theorem part_keiki : scan (.fork initial deck) 13 f_keiki 5 90850 104908 = true := by decide +kernel
theorem part_keikm : scan (.fork initial deck) 13 f_keikm 5 130850 104912 = true := by decide +kernel
theorem part_keik : scan (.fork initial deck) 14 f_keik 4 10850 10490 = true := by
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
    · exact part_keiki
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keikm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_keil : scan (.fork initial deck) 14 f_keil 4 11850 10491 = true := by decide +kernel
theorem part_keim : scan (.fork initial deck) 14 f_keim 4 12850 10492 = true := by decide +kernel
theorem part_keio : scan (.fork initial deck) 14 f_keio 4 14850 10494 = true := by decide +kernel
theorem part_kei : scan (.fork initial deck) 15 f_kei 3 850 1048 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_keia
  · apply takeCell
    · decide +kernel
    · exact part_keib
  · apply takeCell
    · decide +kernel
    · exact part_keic
  · apply takeCell
    · decide +kernel
    · exact part_keid
  · apply takeCell
    · decide +kernel
    · exact part_keie
  · apply takeCell
    · decide +kernel
    · exact part_keif
  · apply takeCell
    · decide +kernel
    · exact part_keig
  · apply takeCell
    · decide +kernel
    · exact part_keih
  · apply takeCell
    · decide +kernel
    · exact part_keii
  · apply takeCell
    · decide +kernel
    · exact part_keij
  · apply takeCell
    · decide +kernel
    · exact part_keik
  · apply takeCell
    · decide +kernel
    · exact part_keil
  · apply takeCell
    · decide +kernel
    · exact part_keim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kejd : scan (.fork initial deck) 14 f_kejd 4 3950 10493 = true := by decide +kernel
theorem part_keje : scan (.fork initial deck) 14 f_keje 4 4950 10494 = true := by decide +kernel
theorem part_kejf : scan (.fork initial deck) 14 f_kejf 4 5950 10495 = true := by decide +kernel
theorem part_kejg : scan (.fork initial deck) 14 f_kejg 4 6950 10496 = true := by decide +kernel
theorem part_kejh : scan (.fork initial deck) 14 f_kejh 4 7950 10497 = true := by decide +kernel
theorem part_keji : scan (.fork initial deck) 14 f_keji 4 8950 10498 = true := by decide +kernel
theorem part_kejj : scan (.fork initial deck) 14 f_kejj 4 9950 10499 = true := by decide +kernel
theorem part_kejk : scan (.fork initial deck) 14 f_kejk 4 10950 10500 = true := by decide +kernel
theorem part_kejl : scan (.fork initial deck) 14 f_kejl 4 11950 10501 = true := by decide +kernel
theorem part_kejm : scan (.fork initial deck) 14 f_kejm 4 12950 10502 = true := by decide +kernel
theorem part_kejn : scan (.fork initial deck) 14 f_kejn 4 13950 10503 = true := by decide +kernel
theorem part_kejo : scan (.fork initial deck) 14 f_kejo 4 14950 10504 = true := by decide +kernel
theorem part_kej : scan (.fork initial deck) 15 f_kej 3 950 1049 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kejd
  · apply takeCell
    · decide +kernel
    · exact part_keje
  · apply takeCell
    · decide +kernel
    · exact part_kejf
  · apply takeCell
    · decide +kernel
    · exact part_kejg
  · apply takeCell
    · decide +kernel
    · exact part_kejh
  · apply takeCell
    · decide +kernel
    · exact part_keji
  · apply takeCell
    · decide +kernel
    · exact part_kejj
  · apply takeCell
    · decide +kernel
    · exact part_kejk
  · apply takeCell
    · decide +kernel
    · exact part_kejl
  · apply takeCell
    · decide +kernel
    · exact part_kejm
  · apply takeCell
    · decide +kernel
    · exact part_kejn
  · apply takeCell
    · decide +kernel
    · exact part_kejo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_keka : scan (.fork initial deck) 14 f_keka 4 1050 10500 = true := by decide +kernel
theorem part_keke : scan (.fork initial deck) 14 f_keke 4 5050 10504 = true := by decide +kernel
theorem part_kekf : scan (.fork initial deck) 14 f_kekf 4 6050 10505 = true := by decide +kernel
theorem part_kekg : scan (.fork initial deck) 14 f_kekg 4 7050 10506 = true := by decide +kernel
theorem part_kekh : scan (.fork initial deck) 14 f_kekh 4 8050 10507 = true := by decide +kernel
theorem part_keki : scan (.fork initial deck) 14 f_keki 4 9050 10508 = true := by decide +kernel
theorem part_kekj : scan (.fork initial deck) 14 f_kekj 4 10050 10509 = true := by decide +kernel
theorem part_kekk : scan (.fork initial deck) 14 f_kekk 4 11050 10510 = true := by decide +kernel
theorem part_kekl : scan (.fork initial deck) 14 f_kekl 4 12050 10511 = true := by decide +kernel
theorem part_kekm : scan (.fork initial deck) 14 f_kekm 4 13050 10512 = true := by decide +kernel
theorem part_kekn : scan (.fork initial deck) 14 f_kekn 4 14050 10513 = true := by decide +kernel
theorem part_keko : scan (.fork initial deck) 14 f_keko 4 15050 10514 = true := by decide +kernel
theorem part_kekp : scan (.fork initial deck) 14 f_kekp 4 16050 10515 = true := by decide +kernel
theorem part_kek : scan (.fork initial deck) 15 f_kek 3 1050 1050 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_keka
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keke
  · apply takeCell
    · decide +kernel
    · exact part_kekf
  · apply takeCell
    · decide +kernel
    · exact part_kekg
  · apply takeCell
    · decide +kernel
    · exact part_kekh
  · apply takeCell
    · decide +kernel
    · exact part_keki
  · apply takeCell
    · decide +kernel
    · exact part_kekj
  · apply takeCell
    · decide +kernel
    · exact part_kekk
  · apply takeCell
    · decide +kernel
    · exact part_kekl
  · apply takeCell
    · decide +kernel
    · exact part_kekm
  · apply takeCell
    · decide +kernel
    · exact part_kekn
  · apply takeCell
    · decide +kernel
    · exact part_keko
  · apply takeCell
    · decide +kernel
    · exact part_kekp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kelg : scan (.fork initial deck) 14 f_kelg 4 7150 10516 = true := by decide +kernel
theorem part_kelh : scan (.fork initial deck) 14 f_kelh 4 8150 10517 = true := by decide +kernel
theorem part_keli : scan (.fork initial deck) 14 f_keli 4 9150 10518 = true := by decide +kernel
theorem part_kelj : scan (.fork initial deck) 14 f_kelj 4 10150 10519 = true := by decide +kernel
theorem part_kell : scan (.fork initial deck) 14 f_kell 4 12150 10521 = true := by decide +kernel
theorem part_kelmh : scan (.fork initial deck) 13 f_kelmh 5 83150 105227 = true := by decide +kernel
theorem part_kelmi : scan (.fork initial deck) 13 f_kelmi 5 93150 105228 = true := by decide +kernel
theorem part_kelml : scan (.fork initial deck) 13 f_kelml 5 123150 105231 = true := by decide +kernel
theorem part_kelmm : scan (.fork initial deck) 13 f_kelmm 5 133150 105232 = true := by decide +kernel
theorem part_kelmq : scan (.fork initial deck) 13 f_kelmq 5 173150 105236 = true := by decide +kernel
theorem part_kelm : scan (.fork initial deck) 14 f_kelm 4 13150 10522 = true := by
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
    · exact part_kelmh
  · apply takeCell
    · decide +kernel
    · exact part_kelmi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kelml
  · apply takeCell
    · decide +kernel
    · exact part_kelmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kelmq
  · decide +kernel
  · decide +kernel

theorem part_keln : scan (.fork initial deck) 14 f_keln 4 14150 10523 = true := by decide +kernel
theorem part_kelo : scan (.fork initial deck) 14 f_kelo 4 15150 10524 = true := by decide +kernel
theorem part_kelq : scan (.fork initial deck) 14 f_kelq 4 17150 10526 = true := by decide +kernel
theorem part_kelr : scan (.fork initial deck) 14 f_kelr 4 18150 10527 = true := by decide +kernel
theorem part_kel : scan (.fork initial deck) 15 f_kel 3 1150 1051 = true := by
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
    · exact part_kelg
  · apply takeCell
    · decide +kernel
    · exact part_kelh
  · apply takeCell
    · decide +kernel
    · exact part_keli
  · apply takeCell
    · decide +kernel
    · exact part_kelj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kell
  · apply takeCell
    · decide +kernel
    · exact part_kelm
  · apply takeCell
    · decide +kernel
    · exact part_keln
  · apply takeCell
    · decide +kernel
    · exact part_kelo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kelq
  · apply takeCell
    · decide +kernel
    · exact part_kelr
  · decide +kernel

theorem part_kemc : scan (.fork initial deck) 14 f_kemc 4 3250 10522 = true := by decide +kernel
theorem part_keme : scan (.fork initial deck) 14 f_keme 4 5250 10524 = true := by decide +kernel
theorem part_kemg : scan (.fork initial deck) 14 f_kemg 4 7250 10526 = true := by decide +kernel
theorem part_kemh : scan (.fork initial deck) 14 f_kemh 4 8250 10527 = true := by decide +kernel
theorem part_kemj : scan (.fork initial deck) 14 f_kemj 4 10250 10529 = true := by decide +kernel
theorem part_keml : scan (.fork initial deck) 14 f_keml 4 12250 10531 = true := by decide +kernel
theorem part_kemm : scan (.fork initial deck) 14 f_kemm 4 13250 10532 = true := by decide +kernel
theorem part_kemn : scan (.fork initial deck) 14 f_kemn 4 14250 10533 = true := by decide +kernel
theorem part_kemo : scan (.fork initial deck) 14 f_kemo 4 15250 10534 = true := by decide +kernel
theorem part_kemp : scan (.fork initial deck) 14 f_kemp 4 16250 10535 = true := by decide +kernel
theorem part_kems : scan (.fork initial deck) 14 f_kems 4 19250 10538 = true := by decide +kernel
theorem part_kem : scan (.fork initial deck) 15 f_kem 3 1250 1052 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kemc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kemg
  · apply takeCell
    · decide +kernel
    · exact part_kemh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kemj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keml
  · apply takeCell
    · decide +kernel
    · exact part_kemm
  · apply takeCell
    · decide +kernel
    · exact part_kemn
  · apply takeCell
    · decide +kernel
    · exact part_kemo
  · apply takeCell
    · decide +kernel
    · exact part_kemp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kems

theorem part_kena : scan (.fork initial deck) 14 f_kena 4 1350 10530 = true := by decide +kernel
theorem part_kend : scan (.fork initial deck) 14 f_kend 4 4350 10533 = true := by decide +kernel
theorem part_kenj : scan (.fork initial deck) 14 f_kenj 4 10350 10539 = true := by decide +kernel
theorem part_kenk : scan (.fork initial deck) 14 f_kenk 4 11350 10540 = true := by decide +kernel
theorem part_kenl : scan (.fork initial deck) 14 f_kenl 4 12350 10541 = true := by decide +kernel
theorem part_kenm : scan (.fork initial deck) 14 f_kenm 4 13350 10542 = true := by decide +kernel
theorem part_ken : scan (.fork initial deck) 15 f_ken 3 1350 1053 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kena
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kend
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kenj
  · apply takeCell
    · decide +kernel
    · exact part_kenk
  · apply takeCell
    · decide +kernel
    · exact part_kenl
  · apply takeCell
    · decide +kernel
    · exact part_kenm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_keoa : scan (.fork initial deck) 14 f_keoa 4 1450 10540 = true := by decide +kernel
theorem part_keof : scan (.fork initial deck) 14 f_keof 4 6450 10545 = true := by decide +kernel
theorem part_keog : scan (.fork initial deck) 14 f_keog 4 7450 10546 = true := by decide +kernel
theorem part_keoh : scan (.fork initial deck) 14 f_keoh 4 8450 10547 = true := by decide +kernel
theorem part_keoi : scan (.fork initial deck) 14 f_keoi 4 9450 10548 = true := by decide +kernel
theorem part_keoo : scan (.fork initial deck) 14 f_keoo 4 15450 10554 = true := by decide +kernel
theorem part_keop : scan (.fork initial deck) 14 f_keop 4 16450 10555 = true := by decide +kernel
theorem part_keoq : scan (.fork initial deck) 14 f_keoq 4 17450 10556 = true := by decide +kernel
theorem part_keor : scan (.fork initial deck) 14 f_keor 4 18450 10557 = true := by decide +kernel
theorem part_keos : scan (.fork initial deck) 14 f_keos 4 19450 10558 = true := by decide +kernel
theorem part_keo : scan (.fork initial deck) 15 f_keo 3 1450 1054 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_keoa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keof
  · apply takeCell
    · decide +kernel
    · exact part_keog
  · apply takeCell
    · decide +kernel
    · exact part_keoh
  · apply takeCell
    · decide +kernel
    · exact part_keoi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keoo
  · apply takeCell
    · decide +kernel
    · exact part_keop
  · apply takeCell
    · decide +kernel
    · exact part_keoq
  · apply takeCell
    · decide +kernel
    · exact part_keor
  · apply takeCell
    · decide +kernel
    · exact part_keos

theorem part_kepc : scan (.fork initial deck) 14 f_kepc 4 3550 10552 = true := by decide +kernel
theorem part_kepd : scan (.fork initial deck) 14 f_kepd 4 4550 10553 = true := by decide +kernel
theorem part_kepei : scan (.fork initial deck) 13 f_kepei 5 85550 105548 = true := by decide +kernel
theorem part_kepel : scan (.fork initial deck) 13 f_kepel 5 115550 105551 = true := by decide +kernel
theorem part_kepep : scan (.fork initial deck) 13 f_kepep 5 155550 105555 = true := by decide +kernel
theorem part_kepeq : scan (.fork initial deck) 13 f_kepeq 5 165550 105556 = true := by decide +kernel
theorem part_keper : scan (.fork initial deck) 13 f_keper 5 175550 105557 = true := by decide +kernel
theorem part_kepe : scan (.fork initial deck) 14 f_kepe 4 5550 10554 = true := by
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
    · exact part_kepei
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kepel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kepep
  · apply takeCell
    · decide +kernel
    · exact part_kepeq
  · apply takeCell
    · decide +kernel
    · exact part_keper
  · decide +kernel

theorem part_kepf : scan (.fork initial deck) 14 f_kepf 4 6550 10555 = true := by decide +kernel
theorem part_kepj : scan (.fork initial deck) 14 f_kepj 4 10550 10559 = true := by decide +kernel
theorem part_kepl : scan (.fork initial deck) 14 f_kepl 4 12550 10561 = true := by decide +kernel
theorem part_kepm : scan (.fork initial deck) 14 f_kepm 4 13550 10562 = true := by decide +kernel
theorem part_kepn : scan (.fork initial deck) 14 f_kepn 4 14550 10563 = true := by decide +kernel
theorem part_kep : scan (.fork initial deck) 15 f_kep 3 1550 1055 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kepc
  · apply takeCell
    · decide +kernel
    · exact part_kepd
  · apply takeCell
    · decide +kernel
    · exact part_kepe
  · apply takeCell
    · decide +kernel
    · exact part_kepf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kepj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kepl
  · apply takeCell
    · decide +kernel
    · exact part_kepm
  · apply takeCell
    · decide +kernel
    · exact part_kepn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_keqa : scan (.fork initial deck) 14 f_keqa 4 1650 10560 = true := by decide +kernel
theorem part_keqc : scan (.fork initial deck) 14 f_keqc 4 3650 10562 = true := by decide +kernel
theorem part_keqd : scan (.fork initial deck) 14 f_keqd 4 4650 10563 = true := by decide +kernel
theorem part_keqe : scan (.fork initial deck) 14 f_keqe 4 5650 10564 = true := by decide +kernel
theorem part_keqh : scan (.fork initial deck) 14 f_keqh 4 8650 10567 = true := by decide +kernel
theorem part_keqi : scan (.fork initial deck) 14 f_keqi 4 9650 10568 = true := by decide +kernel
theorem part_keqj : scan (.fork initial deck) 14 f_keqj 4 10650 10569 = true := by decide +kernel
theorem part_keqk : scan (.fork initial deck) 14 f_keqk 4 11650 10570 = true := by decide +kernel
theorem part_keql : scan (.fork initial deck) 14 f_keql 4 12650 10571 = true := by decide +kernel
theorem part_keqq : scan (.fork initial deck) 14 f_keqq 4 17650 10576 = true := by decide +kernel
theorem part_keqr : scan (.fork initial deck) 14 f_keqr 4 18650 10577 = true := by decide +kernel
theorem part_keqs : scan (.fork initial deck) 14 f_keqs 4 19650 10578 = true := by decide +kernel
theorem part_keq : scan (.fork initial deck) 15 f_keq 3 1650 1056 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_keqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keqc
  · apply takeCell
    · decide +kernel
    · exact part_keqd
  · apply takeCell
    · decide +kernel
    · exact part_keqe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keqh
  · apply takeCell
    · decide +kernel
    · exact part_keqi
  · apply takeCell
    · decide +kernel
    · exact part_keqj
  · apply takeCell
    · decide +kernel
    · exact part_keqk
  · apply takeCell
    · decide +kernel
    · exact part_keql
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keqq
  · apply takeCell
    · decide +kernel
    · exact part_keqr
  · apply takeCell
    · decide +kernel
    · exact part_keqs

theorem part_kera : scan (.fork initial deck) 14 f_kera 4 1750 10570 = true := by decide +kernel
theorem part_kerb : scan (.fork initial deck) 14 f_kerb 4 2750 10571 = true := by decide +kernel
theorem part_kerd : scan (.fork initial deck) 14 f_kerd 4 4750 10573 = true := by decide +kernel
theorem part_kerj : scan (.fork initial deck) 14 f_kerj 4 10750 10579 = true := by decide +kernel
theorem part_ker : scan (.fork initial deck) 15 f_ker 3 1750 1057 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kera
  · apply takeCell
    · decide +kernel
    · exact part_kerb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kerd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kerj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kese : scan (.fork initial deck) 14 f_kese 4 5850 10584 = true := by decide +kernel
theorem part_kesf : scan (.fork initial deck) 14 f_kesf 4 6850 10585 = true := by decide +kernel
theorem part_kesg : scan (.fork initial deck) 14 f_kesg 4 7850 10586 = true := by decide +kernel
theorem part_kesh : scan (.fork initial deck) 14 f_kesh 4 8850 10587 = true := by decide +kernel
theorem part_kesi : scan (.fork initial deck) 14 f_kesi 4 9850 10588 = true := by decide +kernel
theorem part_kesm : scan (.fork initial deck) 14 f_kesm 4 13850 10592 = true := by decide +kernel
theorem part_keso : scan (.fork initial deck) 14 f_keso 4 15850 10594 = true := by decide +kernel
theorem part_kesp : scan (.fork initial deck) 14 f_kesp 4 16850 10595 = true := by decide +kernel
theorem part_kesq : scan (.fork initial deck) 14 f_kesq 4 17850 10596 = true := by decide +kernel
theorem part_kess : scan (.fork initial deck) 14 f_kess 4 19850 10598 = true := by decide +kernel
theorem part_kes : scan (.fork initial deck) 15 f_kes 3 1850 1058 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kese
  · apply takeCell
    · decide +kernel
    · exact part_kesf
  · apply takeCell
    · decide +kernel
    · exact part_kesg
  · apply takeCell
    · decide +kernel
    · exact part_kesh
  · apply takeCell
    · decide +kernel
    · exact part_kesi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kesm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_keso
  · apply takeCell
    · decide +kernel
    · exact part_kesp
  · apply takeCell
    · decide +kernel
    · exact part_kesq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kess

theorem part_ke : scan (.fork initial deck) 16 f_ke 2 50 104 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kee
  · apply takeCell
    · decide +kernel
    · exact part_kef
  · apply takeCell
    · decide +kernel
    · exact part_keg
  · apply takeCell
    · decide +kernel
    · exact part_keh
  · apply takeCell
    · decide +kernel
    · exact part_kei
  · apply takeCell
    · decide +kernel
    · exact part_kej
  · apply takeCell
    · decide +kernel
    · exact part_kek
  · apply takeCell
    · decide +kernel
    · exact part_kel
  · apply takeCell
    · decide +kernel
    · exact part_kem
  · apply takeCell
    · decide +kernel
    · exact part_ken
  · apply takeCell
    · decide +kernel
    · exact part_keo
  · apply takeCell
    · decide +kernel
    · exact part_kep
  · apply takeCell
    · decide +kernel
    · exact part_keq
  · apply takeCell
    · decide +kernel
    · exact part_ker
  · apply takeCell
    · decide +kernel
    · exact part_kes

theorem part_kfa : scan (.fork initial deck) 15 f_kfa 3 60 1050 = true := by decide +kernel
theorem part_kfba : scan (.fork initial deck) 14 f_kfba 4 160 10510 = true := by decide +kernel
theorem part_kfbf : scan (.fork initial deck) 14 f_kfbf 4 5160 10515 = true := by decide +kernel
theorem part_kfbn : scan (.fork initial deck) 14 f_kfbn 4 13160 10523 = true := by decide +kernel
theorem part_kfb : scan (.fork initial deck) 15 f_kfb 3 160 1051 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kfba
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfbf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfbn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kfcg : scan (.fork initial deck) 14 f_kfcg 4 6260 10526 = true := by decide +kernel
theorem part_kfch : scan (.fork initial deck) 14 f_kfch 4 7260 10527 = true := by decide +kernel
theorem part_kfci : scan (.fork initial deck) 14 f_kfci 4 8260 10528 = true := by decide +kernel
theorem part_kfcj : scan (.fork initial deck) 14 f_kfcj 4 9260 10529 = true := by decide +kernel
theorem part_kfck : scan (.fork initial deck) 14 f_kfck 4 10260 10530 = true := by decide +kernel
theorem part_kfco : scan (.fork initial deck) 14 f_kfco 4 14260 10534 = true := by decide +kernel
theorem part_kfcp : scan (.fork initial deck) 14 f_kfcp 4 15260 10535 = true := by decide +kernel
theorem part_kfcq : scan (.fork initial deck) 14 f_kfcq 4 16260 10536 = true := by decide +kernel
theorem part_kfcr : scan (.fork initial deck) 14 f_kfcr 4 17260 10537 = true := by decide +kernel
theorem part_kfcs : scan (.fork initial deck) 14 f_kfcs 4 18260 10538 = true := by decide +kernel
theorem part_kfc : scan (.fork initial deck) 15 f_kfc 3 260 1052 = true := by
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
    · exact part_kfcg
  · apply takeCell
    · decide +kernel
    · exact part_kfch
  · apply takeCell
    · decide +kernel
    · exact part_kfci
  · apply takeCell
    · decide +kernel
    · exact part_kfcj
  · apply takeCell
    · decide +kernel
    · exact part_kfck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfco
  · apply takeCell
    · decide +kernel
    · exact part_kfcp
  · apply takeCell
    · decide +kernel
    · exact part_kfcq
  · apply takeCell
    · decide +kernel
    · exact part_kfcr
  · apply takeCell
    · decide +kernel
    · exact part_kfcs

theorem part_kfdd : scan (.fork initial deck) 14 f_kfdd 4 3360 10533 = true := by decide +kernel
theorem part_kfdf : scan (.fork initial deck) 14 f_kfdf 4 5360 10535 = true := by decide +kernel
theorem part_kfdg : scan (.fork initial deck) 14 f_kfdg 4 6360 10536 = true := by decide +kernel
theorem part_kfdh : scan (.fork initial deck) 14 f_kfdh 4 7360 10537 = true := by decide +kernel
theorem part_kfdl : scan (.fork initial deck) 14 f_kfdl 4 11360 10541 = true := by decide +kernel
theorem part_kfdm : scan (.fork initial deck) 14 f_kfdm 4 12360 10542 = true := by decide +kernel
theorem part_kfdn : scan (.fork initial deck) 14 f_kfdn 4 13360 10543 = true := by decide +kernel
theorem part_kfdo : scan (.fork initial deck) 14 f_kfdo 4 14360 10544 = true := by decide +kernel
theorem part_kfdp : scan (.fork initial deck) 14 f_kfdp 4 15360 10545 = true := by decide +kernel
theorem part_kfd : scan (.fork initial deck) 15 f_kfd 3 360 1053 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfdd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfdf
  · apply takeCell
    · decide +kernel
    · exact part_kfdg
  · apply takeCell
    · decide +kernel
    · exact part_kfdh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfdl
  · apply takeCell
    · decide +kernel
    · exact part_kfdm
  · apply takeCell
    · decide +kernel
    · exact part_kfdn
  · apply takeCell
    · decide +kernel
    · exact part_kfdo
  · apply takeCell
    · decide +kernel
    · exact part_kfdp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kfeb : scan (.fork initial deck) 14 f_kfeb 4 1460 10541 = true := by decide +kernel
theorem part_kfed : scan (.fork initial deck) 14 f_kfed 4 3460 10543 = true := by decide +kernel
theorem part_kfej : scan (.fork initial deck) 14 f_kfej 4 9460 10549 = true := by decide +kernel
theorem part_kfes : scan (.fork initial deck) 14 f_kfes 4 18460 10558 = true := by decide +kernel
theorem part_kfe : scan (.fork initial deck) 15 f_kfe 3 460 1054 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfeb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfed
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfej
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
    · exact part_kfes

theorem part_kffa : scan (.fork initial deck) 14 f_kffa 4 560 10550 = true := by decide +kernel
theorem part_kffk : scan (.fork initial deck) 14 f_kffk 4 10560 10560 = true := by decide +kernel
theorem part_kffn : scan (.fork initial deck) 14 f_kffn 4 13560 10563 = true := by decide +kernel
theorem part_kffo : scan (.fork initial deck) 14 f_kffo 4 14560 10564 = true := by decide +kernel
theorem part_kffp : scan (.fork initial deck) 14 f_kffp 4 15560 10565 = true := by decide +kernel
theorem part_kffr : scan (.fork initial deck) 14 f_kffr 4 17560 10567 = true := by decide +kernel
theorem part_kffs : scan (.fork initial deck) 14 f_kffs 4 18560 10568 = true := by decide +kernel
theorem part_kff : scan (.fork initial deck) 15 f_kff 3 560 1055 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kffa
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
    · exact part_kffk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kffn
  · apply takeCell
    · decide +kernel
    · exact part_kffo
  · apply takeCell
    · decide +kernel
    · exact part_kffp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kffr
  · apply takeCell
    · decide +kernel
    · exact part_kffs

theorem part_kfga : scan (.fork initial deck) 14 f_kfga 4 660 10560 = true := by decide +kernel
theorem part_kfgb : scan (.fork initial deck) 14 f_kfgb 4 1660 10561 = true := by decide +kernel
theorem part_kfgc : scan (.fork initial deck) 14 f_kfgc 4 2660 10562 = true := by decide +kernel
theorem part_kfgd : scan (.fork initial deck) 14 f_kfgd 4 3660 10563 = true := by decide +kernel
theorem part_kfge : scan (.fork initial deck) 14 f_kfge 4 4660 10564 = true := by decide +kernel
theorem part_kfgh : scan (.fork initial deck) 14 f_kfgh 4 7660 10567 = true := by decide +kernel
theorem part_kfgi : scan (.fork initial deck) 14 f_kfgi 4 8660 10568 = true := by decide +kernel
theorem part_kfgj : scan (.fork initial deck) 14 f_kfgj 4 9660 10569 = true := by decide +kernel
theorem part_kfgk : scan (.fork initial deck) 14 f_kfgk 4 10660 10570 = true := by decide +kernel
theorem part_kfg : scan (.fork initial deck) 15 f_kfg 3 660 1056 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kfga
  · apply takeCell
    · decide +kernel
    · exact part_kfgb
  · apply takeCell
    · decide +kernel
    · exact part_kfgc
  · apply takeCell
    · decide +kernel
    · exact part_kfgd
  · apply takeCell
    · decide +kernel
    · exact part_kfge
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfgh
  · apply takeCell
    · decide +kernel
    · exact part_kfgi
  · apply takeCell
    · decide +kernel
    · exact part_kfgj
  · apply takeCell
    · decide +kernel
    · exact part_kfgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kfhb : scan (.fork initial deck) 14 f_kfhb 4 1760 10571 = true := by decide +kernel
theorem part_kfhc : scan (.fork initial deck) 14 f_kfhc 4 2760 10572 = true := by decide +kernel
theorem part_kfhe : scan (.fork initial deck) 14 f_kfhe 4 4760 10574 = true := by decide +kernel
theorem part_kfhf : scan (.fork initial deck) 14 f_kfhf 4 5760 10575 = true := by decide +kernel
theorem part_kfhg : scan (.fork initial deck) 14 f_kfhg 4 6760 10576 = true := by decide +kernel
theorem part_kfhh : scan (.fork initial deck) 14 f_kfhh 4 7760 10577 = true := by decide +kernel
theorem part_kfhi : scan (.fork initial deck) 14 f_kfhi 4 8760 10578 = true := by decide +kernel
theorem part_kfhk : scan (.fork initial deck) 14 f_kfhk 4 10760 10580 = true := by decide +kernel
theorem part_kfh : scan (.fork initial deck) 15 f_kfh 3 760 1057 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfhb
  · apply takeCell
    · decide +kernel
    · exact part_kfhc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfhe
  · apply takeCell
    · decide +kernel
    · exact part_kfhf
  · apply takeCell
    · decide +kernel
    · exact part_kfhg
  · apply takeCell
    · decide +kernel
    · exact part_kfhh
  · apply takeCell
    · decide +kernel
    · exact part_kfhi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kfic : scan (.fork initial deck) 14 f_kfic 4 2860 10582 = true := by decide +kernel
theorem part_kfid : scan (.fork initial deck) 14 f_kfid 4 3860 10583 = true := by decide +kernel
theorem part_kfif : scan (.fork initial deck) 14 f_kfif 4 5860 10585 = true := by decide +kernel
theorem part_kfig : scan (.fork initial deck) 14 f_kfig 4 6860 10586 = true := by decide +kernel
theorem part_kfih : scan (.fork initial deck) 14 f_kfih 4 7860 10587 = true := by decide +kernel
theorem part_kfi : scan (.fork initial deck) 15 f_kfi 3 860 1058 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfic
  · apply takeCell
    · decide +kernel
    · exact part_kfid
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfif
  · apply takeCell
    · decide +kernel
    · exact part_kfig
  · apply takeCell
    · decide +kernel
    · exact part_kfih
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kfjc : scan (.fork initial deck) 14 f_kfjc 4 2960 10592 = true := by decide +kernel
theorem part_kfjd : scan (.fork initial deck) 14 f_kfjd 4 3960 10593 = true := by decide +kernel
theorem part_kfje : scan (.fork initial deck) 14 f_kfje 4 4960 10594 = true := by decide +kernel
theorem part_kfjf : scan (.fork initial deck) 14 f_kfjf 4 5960 10595 = true := by decide +kernel
theorem part_kfjg : scan (.fork initial deck) 14 f_kfjg 4 6960 10596 = true := by decide +kernel
theorem part_kfjh : scan (.fork initial deck) 14 f_kfjh 4 7960 10597 = true := by decide +kernel
theorem part_kfji : scan (.fork initial deck) 14 f_kfji 4 8960 10598 = true := by decide +kernel
theorem part_kfjj : scan (.fork initial deck) 14 f_kfjj 4 9960 10599 = true := by decide +kernel
theorem part_kfjk : scan (.fork initial deck) 14 f_kfjk 4 10960 10600 = true := by decide +kernel
theorem part_kfjl : scan (.fork initial deck) 14 f_kfjl 4 11960 10601 = true := by decide +kernel
theorem part_kfjq : scan (.fork initial deck) 14 f_kfjq 4 16960 10606 = true := by decide +kernel
theorem part_kfjr : scan (.fork initial deck) 14 f_kfjr 4 17960 10607 = true := by decide +kernel
theorem part_kfj : scan (.fork initial deck) 15 f_kfj 3 960 1059 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfjc
  · apply takeCell
    · decide +kernel
    · exact part_kfjd
  · apply takeCell
    · decide +kernel
    · exact part_kfje
  · apply takeCell
    · decide +kernel
    · exact part_kfjf
  · apply takeCell
    · decide +kernel
    · exact part_kfjg
  · apply takeCell
    · decide +kernel
    · exact part_kfjh
  · apply takeCell
    · decide +kernel
    · exact part_kfji
  · apply takeCell
    · decide +kernel
    · exact part_kfjj
  · apply takeCell
    · decide +kernel
    · exact part_kfjk
  · apply takeCell
    · decide +kernel
    · exact part_kfjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfjq
  · apply takeCell
    · decide +kernel
    · exact part_kfjr
  · decide +kernel

theorem part_kfke : scan (.fork initial deck) 14 f_kfke 4 5060 10604 = true := by decide +kernel
theorem part_kfkf : scan (.fork initial deck) 14 f_kfkf 4 6060 10605 = true := by decide +kernel
theorem part_kfki : scan (.fork initial deck) 14 f_kfki 4 9060 10608 = true := by decide +kernel
theorem part_kfkj : scan (.fork initial deck) 14 f_kfkj 4 10060 10609 = true := by decide +kernel
theorem part_kfkk : scan (.fork initial deck) 14 f_kfkk 4 11060 10610 = true := by decide +kernel
theorem part_kfk : scan (.fork initial deck) 15 f_kfk 3 1060 1060 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfke
  · apply takeCell
    · decide +kernel
    · exact part_kfkf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfki
  · apply takeCell
    · decide +kernel
    · exact part_kfkj
  · apply takeCell
    · decide +kernel
    · exact part_kfkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kflf : scan (.fork initial deck) 14 f_kflf 4 6160 10615 = true := by decide +kernel
theorem part_kflg : scan (.fork initial deck) 14 f_kflg 4 7160 10616 = true := by decide +kernel
theorem part_kflh : scan (.fork initial deck) 14 f_kflh 4 8160 10617 = true := by decide +kernel
theorem part_kfli : scan (.fork initial deck) 14 f_kfli 4 9160 10618 = true := by decide +kernel
theorem part_kflj : scan (.fork initial deck) 14 f_kflj 4 10160 10619 = true := by decide +kernel
theorem part_kfll : scan (.fork initial deck) 14 f_kfll 4 12160 10621 = true := by decide +kernel
theorem part_kflm : scan (.fork initial deck) 14 f_kflm 4 13160 10622 = true := by decide +kernel
theorem part_kfln : scan (.fork initial deck) 14 f_kfln 4 14160 10623 = true := by decide +kernel
theorem part_kflo : scan (.fork initial deck) 14 f_kflo 4 15160 10624 = true := by decide +kernel
theorem part_kflp : scan (.fork initial deck) 14 f_kflp 4 16160 10625 = true := by decide +kernel
theorem part_kfl : scan (.fork initial deck) 15 f_kfl 3 1160 1061 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kflf
  · apply takeCell
    · decide +kernel
    · exact part_kflg
  · apply takeCell
    · decide +kernel
    · exact part_kflh
  · apply takeCell
    · decide +kernel
    · exact part_kfli
  · apply takeCell
    · decide +kernel
    · exact part_kflj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfll
  · apply takeCell
    · decide +kernel
    · exact part_kflm
  · apply takeCell
    · decide +kernel
    · exact part_kfln
  · apply takeCell
    · decide +kernel
    · exact part_kflo
  · apply takeCell
    · decide +kernel
    · exact part_kflp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kfmb : scan (.fork initial deck) 14 f_kfmb 4 2260 10621 = true := by decide +kernel
theorem part_kfmc : scan (.fork initial deck) 14 f_kfmc 4 3260 10622 = true := by decide +kernel
theorem part_kfmd : scan (.fork initial deck) 14 f_kfmd 4 4260 10623 = true := by decide +kernel
theorem part_kfmf : scan (.fork initial deck) 14 f_kfmf 4 6260 10625 = true := by decide +kernel
theorem part_kfmg : scan (.fork initial deck) 14 f_kfmg 4 7260 10626 = true := by decide +kernel
theorem part_kfmh : scan (.fork initial deck) 14 f_kfmh 4 8260 10627 = true := by decide +kernel
theorem part_kfmi : scan (.fork initial deck) 14 f_kfmi 4 9260 10628 = true := by decide +kernel
theorem part_kfmj : scan (.fork initial deck) 14 f_kfmj 4 10260 10629 = true := by decide +kernel
theorem part_kfmk : scan (.fork initial deck) 14 f_kfmk 4 11260 10630 = true := by decide +kernel
theorem part_kfml : scan (.fork initial deck) 14 f_kfml 4 12260 10631 = true := by decide +kernel
theorem part_kfmm : scan (.fork initial deck) 14 f_kfmm 4 13260 10632 = true := by decide +kernel
theorem part_kfmn : scan (.fork initial deck) 14 f_kfmn 4 14260 10633 = true := by decide +kernel
theorem part_kfmo : scan (.fork initial deck) 14 f_kfmo 4 15260 10634 = true := by decide +kernel
theorem part_kfmp : scan (.fork initial deck) 14 f_kfmp 4 16260 10635 = true := by decide +kernel
theorem part_kfmq : scan (.fork initial deck) 14 f_kfmq 4 17260 10636 = true := by decide +kernel
theorem part_kfms : scan (.fork initial deck) 14 f_kfms 4 19260 10638 = true := by decide +kernel
theorem part_kfm : scan (.fork initial deck) 15 f_kfm 3 1260 1062 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfmb
  · apply takeCell
    · decide +kernel
    · exact part_kfmc
  · apply takeCell
    · decide +kernel
    · exact part_kfmd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfmf
  · apply takeCell
    · decide +kernel
    · exact part_kfmg
  · apply takeCell
    · decide +kernel
    · exact part_kfmh
  · apply takeCell
    · decide +kernel
    · exact part_kfmi
  · apply takeCell
    · decide +kernel
    · exact part_kfmj
  · apply takeCell
    · decide +kernel
    · exact part_kfmk
  · apply takeCell
    · decide +kernel
    · exact part_kfml
  · apply takeCell
    · decide +kernel
    · exact part_kfmm
  · apply takeCell
    · decide +kernel
    · exact part_kfmn
  · apply takeCell
    · decide +kernel
    · exact part_kfmo
  · apply takeCell
    · decide +kernel
    · exact part_kfmp
  · apply takeCell
    · decide +kernel
    · exact part_kfmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfms

theorem part_kfna : scan (.fork initial deck) 14 f_kfna 4 1360 10630 = true := by decide +kernel
theorem part_kfne : scan (.fork initial deck) 14 f_kfne 4 5360 10634 = true := by decide +kernel
theorem part_kfnf : scan (.fork initial deck) 14 f_kfnf 4 6360 10635 = true := by decide +kernel
theorem part_kfng : scan (.fork initial deck) 14 f_kfng 4 7360 10636 = true := by decide +kernel
theorem part_kfnh : scan (.fork initial deck) 14 f_kfnh 4 8360 10637 = true := by decide +kernel
theorem part_kfni : scan (.fork initial deck) 14 f_kfni 4 9360 10638 = true := by decide +kernel
theorem part_kfnj : scan (.fork initial deck) 14 f_kfnj 4 10360 10639 = true := by decide +kernel
theorem part_kfnk : scan (.fork initial deck) 14 f_kfnk 4 11360 10640 = true := by decide +kernel
theorem part_kfnl : scan (.fork initial deck) 14 f_kfnl 4 12360 10641 = true := by decide +kernel
theorem part_kfnm : scan (.fork initial deck) 14 f_kfnm 4 13360 10642 = true := by decide +kernel
theorem part_kfnn : scan (.fork initial deck) 14 f_kfnn 4 14360 10643 = true := by decide +kernel
theorem part_kfno : scan (.fork initial deck) 14 f_kfno 4 15360 10644 = true := by decide +kernel
theorem part_kfnp : scan (.fork initial deck) 14 f_kfnp 4 16360 10645 = true := by decide +kernel
theorem part_kfnq : scan (.fork initial deck) 14 f_kfnq 4 17360 10646 = true := by decide +kernel
theorem part_kfn : scan (.fork initial deck) 15 f_kfn 3 1360 1063 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kfna
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfne
  · apply takeCell
    · decide +kernel
    · exact part_kfnf
  · apply takeCell
    · decide +kernel
    · exact part_kfng
  · apply takeCell
    · decide +kernel
    · exact part_kfnh
  · apply takeCell
    · decide +kernel
    · exact part_kfni
  · apply takeCell
    · decide +kernel
    · exact part_kfnj
  · apply takeCell
    · decide +kernel
    · exact part_kfnk
  · apply takeCell
    · decide +kernel
    · exact part_kfnl
  · apply takeCell
    · decide +kernel
    · exact part_kfnm
  · apply takeCell
    · decide +kernel
    · exact part_kfnn
  · apply takeCell
    · decide +kernel
    · exact part_kfno
  · apply takeCell
    · decide +kernel
    · exact part_kfnp
  · apply takeCell
    · decide +kernel
    · exact part_kfnq
  · decide +kernel
  · decide +kernel

theorem part_kfog : scan (.fork initial deck) 14 f_kfog 4 7460 10646 = true := by decide +kernel
theorem part_kfoj : scan (.fork initial deck) 14 f_kfoj 4 10460 10649 = true := by decide +kernel
theorem part_kfok : scan (.fork initial deck) 14 f_kfok 4 11460 10650 = true := by decide +kernel
theorem part_kfon : scan (.fork initial deck) 14 f_kfon 4 14460 10653 = true := by decide +kernel
theorem part_kfop : scan (.fork initial deck) 14 f_kfop 4 16460 10655 = true := by decide +kernel
theorem part_kfoq : scan (.fork initial deck) 14 f_kfoq 4 17460 10656 = true := by decide +kernel
theorem part_kfos : scan (.fork initial deck) 14 f_kfos 4 19460 10658 = true := by decide +kernel
theorem part_kfo : scan (.fork initial deck) 15 f_kfo 3 1460 1064 = true := by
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
    · exact part_kfog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfoj
  · apply takeCell
    · decide +kernel
    · exact part_kfok
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfon
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfop
  · apply takeCell
    · decide +kernel
    · exact part_kfoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kfos

theorem part_kfp : scan (.fork initial deck) 15 f_kfp 3 1560 1065 = true := by decide +kernel
theorem part_kfq : scan (.fork initial deck) 15 f_kfq 3 1660 1066 = true := by decide +kernel
theorem part_kf : scan (.fork initial deck) 16 f_kf 2 60 105 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kfa
  · apply takeCell
    · decide +kernel
    · exact part_kfb
  · apply takeCell
    · decide +kernel
    · exact part_kfc
  · apply takeCell
    · decide +kernel
    · exact part_kfd
  · apply takeCell
    · decide +kernel
    · exact part_kfe
  · apply takeCell
    · decide +kernel
    · exact part_kff
  · apply takeCell
    · decide +kernel
    · exact part_kfg
  · apply takeCell
    · decide +kernel
    · exact part_kfh
  · apply takeCell
    · decide +kernel
    · exact part_kfi
  · apply takeCell
    · decide +kernel
    · exact part_kfj
  · apply takeCell
    · decide +kernel
    · exact part_kfk
  · apply takeCell
    · decide +kernel
    · exact part_kfl
  · apply takeCell
    · decide +kernel
    · exact part_kfm
  · apply takeCell
    · decide +kernel
    · exact part_kfn
  · apply takeCell
    · decide +kernel
    · exact part_kfo
  · apply takeCell
    · decide +kernel
    · exact part_kfp
  · apply takeCell
    · decide +kernel
    · exact part_kfq
  · decide +kernel
  · decide +kernel

theorem part_kgaa : scan (.fork initial deck) 14 f_kgaa 4 70 10600 = true := by decide +kernel
theorem part_kgab : scan (.fork initial deck) 14 f_kgab 4 1070 10601 = true := by decide +kernel
theorem part_kgac : scan (.fork initial deck) 14 f_kgac 4 2070 10602 = true := by decide +kernel
theorem part_kgae : scan (.fork initial deck) 14 f_kgae 4 4070 10604 = true := by decide +kernel
theorem part_kgak : scan (.fork initial deck) 14 f_kgak 4 10070 10610 = true := by decide +kernel
theorem part_kga : scan (.fork initial deck) 15 f_kga 3 70 1060 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kgaa
  · apply takeCell
    · decide +kernel
    · exact part_kgab
  · apply takeCell
    · decide +kernel
    · exact part_kgac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kgc : scan (.fork initial deck) 15 f_kgc 3 270 1062 = true := by decide +kernel
theorem part_kgg : scan (.fork initial deck) 15 f_kgg 3 670 1066 = true := by decide +kernel
theorem part_kgi : scan (.fork initial deck) 15 f_kgi 3 870 1068 = true := by decide +kernel
theorem part_kgj : scan (.fork initial deck) 15 f_kgj 3 970 1069 = true := by decide +kernel
theorem part_kgka : scan (.fork initial deck) 14 f_kgka 4 1070 10700 = true := by decide +kernel
theorem part_kgkc : scan (.fork initial deck) 14 f_kgkc 4 3070 10702 = true := by decide +kernel
theorem part_kgkd : scan (.fork initial deck) 14 f_kgkd 4 4070 10703 = true := by decide +kernel
theorem part_kgke : scan (.fork initial deck) 14 f_kgke 4 5070 10704 = true := by decide +kernel
theorem part_kgkh : scan (.fork initial deck) 14 f_kgkh 4 8070 10707 = true := by decide +kernel
theorem part_kgkj : scan (.fork initial deck) 14 f_kgkj 4 10070 10709 = true := by decide +kernel
theorem part_kgkk : scan (.fork initial deck) 14 f_kgkk 4 11070 10710 = true := by decide +kernel
theorem part_kgkm : scan (.fork initial deck) 14 f_kgkm 4 13070 10712 = true := by decide +kernel
theorem part_kgk : scan (.fork initial deck) 15 f_kgk 3 1070 1070 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kgka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgkc
  · apply takeCell
    · decide +kernel
    · exact part_kgkd
  · apply takeCell
    · decide +kernel
    · exact part_kgke
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgkj
  · apply takeCell
    · decide +kernel
    · exact part_kgkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kglf : scan (.fork initial deck) 14 f_kglf 4 6170 10715 = true := by decide +kernel
theorem part_kglg : scan (.fork initial deck) 14 f_kglg 4 7170 10716 = true := by decide +kernel
theorem part_kglh : scan (.fork initial deck) 14 f_kglh 4 8170 10717 = true := by decide +kernel
theorem part_kgli : scan (.fork initial deck) 14 f_kgli 4 9170 10718 = true := by decide +kernel
theorem part_kglj : scan (.fork initial deck) 14 f_kglj 4 10170 10719 = true := by decide +kernel
theorem part_kglk : scan (.fork initial deck) 14 f_kglk 4 11170 10720 = true := by decide +kernel
theorem part_kgll : scan (.fork initial deck) 14 f_kgll 4 12170 10721 = true := by decide +kernel
theorem part_kglo : scan (.fork initial deck) 14 f_kglo 4 15170 10724 = true := by decide +kernel
theorem part_kgl : scan (.fork initial deck) 15 f_kgl 3 1170 1071 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kglf
  · apply takeCell
    · decide +kernel
    · exact part_kglg
  · apply takeCell
    · decide +kernel
    · exact part_kglh
  · apply takeCell
    · decide +kernel
    · exact part_kgli
  · apply takeCell
    · decide +kernel
    · exact part_kglj
  · apply takeCell
    · decide +kernel
    · exact part_kglk
  · apply takeCell
    · decide +kernel
    · exact part_kgll
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kglo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kgme : scan (.fork initial deck) 14 f_kgme 4 5270 10724 = true := by decide +kernel
theorem part_kgmg : scan (.fork initial deck) 14 f_kgmg 4 7270 10726 = true := by decide +kernel
theorem part_kgmh : scan (.fork initial deck) 14 f_kgmh 4 8270 10727 = true := by decide +kernel
theorem part_kgmi : scan (.fork initial deck) 14 f_kgmi 4 9270 10728 = true := by decide +kernel
theorem part_kgmj : scan (.fork initial deck) 14 f_kgmj 4 10270 10729 = true := by decide +kernel
theorem part_kgmk : scan (.fork initial deck) 14 f_kgmk 4 11270 10730 = true := by decide +kernel
theorem part_kgmn : scan (.fork initial deck) 14 f_kgmn 4 14270 10733 = true := by decide +kernel
theorem part_kgmo : scan (.fork initial deck) 14 f_kgmo 4 15270 10734 = true := by decide +kernel
theorem part_kgm : scan (.fork initial deck) 15 f_kgm 3 1270 1072 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgmg
  · apply takeCell
    · decide +kernel
    · exact part_kgmh
  · apply takeCell
    · decide +kernel
    · exact part_kgmi
  · apply takeCell
    · decide +kernel
    · exact part_kgmj
  · apply takeCell
    · decide +kernel
    · exact part_kgmk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgmn
  · apply takeCell
    · decide +kernel
    · exact part_kgmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kgn : scan (.fork initial deck) 15 f_kgn 3 1370 1073 = true := by decide +kernel
theorem part_kgo : scan (.fork initial deck) 15 f_kgo 3 1470 1074 = true := by decide +kernel
theorem part_kgp : scan (.fork initial deck) 15 f_kgp 3 1570 1075 = true := by decide +kernel
theorem part_kgq : scan (.fork initial deck) 15 f_kgq 3 1670 1076 = true := by decide +kernel
theorem part_kg : scan (.fork initial deck) 16 f_kg 2 70 106 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kgi
  · apply takeCell
    · decide +kernel
    · exact part_kgj
  · apply takeCell
    · decide +kernel
    · exact part_kgk
  · apply takeCell
    · decide +kernel
    · exact part_kgl
  · apply takeCell
    · decide +kernel
    · exact part_kgm
  · apply takeCell
    · decide +kernel
    · exact part_kgn
  · apply takeCell
    · decide +kernel
    · exact part_kgo
  · apply takeCell
    · decide +kernel
    · exact part_kgp
  · apply takeCell
    · decide +kernel
    · exact part_kgq
  · decide +kernel
  · decide +kernel

theorem part_khh : scan (.fork initial deck) 15 f_khh 3 780 1077 = true := by decide +kernel
theorem part_khi : scan (.fork initial deck) 15 f_khi 3 880 1078 = true := by decide +kernel
theorem part_khj : scan (.fork initial deck) 15 f_khj 3 980 1079 = true := by decide +kernel
theorem part_khkd : scan (.fork initial deck) 14 f_khkd 4 4080 10803 = true := by decide +kernel
theorem part_khkg : scan (.fork initial deck) 14 f_khkg 4 7080 10806 = true := by decide +kernel
theorem part_khkh : scan (.fork initial deck) 14 f_khkh 4 8080 10807 = true := by decide +kernel
theorem part_khki : scan (.fork initial deck) 14 f_khki 4 9080 10808 = true := by decide +kernel
theorem part_khkj : scan (.fork initial deck) 14 f_khkj 4 10080 10809 = true := by decide +kernel
theorem part_khk : scan (.fork initial deck) 15 f_khk 3 1080 1080 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khkd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khkg
  · apply takeCell
    · decide +kernel
    · exact part_khkh
  · apply takeCell
    · decide +kernel
    · exact part_khki
  · apply takeCell
    · decide +kernel
    · exact part_khkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_khlg : scan (.fork initial deck) 14 f_khlg 4 7180 10816 = true := by decide +kernel
theorem part_khlj : scan (.fork initial deck) 14 f_khlj 4 10180 10819 = true := by decide +kernel
theorem part_khlk : scan (.fork initial deck) 14 f_khlk 4 11180 10820 = true := by decide +kernel
theorem part_khll : scan (.fork initial deck) 14 f_khll 4 12180 10821 = true := by decide +kernel
theorem part_khlm : scan (.fork initial deck) 14 f_khlm 4 13180 10822 = true := by decide +kernel
theorem part_khln : scan (.fork initial deck) 14 f_khln 4 14180 10823 = true := by decide +kernel
theorem part_khl : scan (.fork initial deck) 15 f_khl 3 1180 1081 = true := by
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
    · exact part_khlg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khlj
  · apply takeCell
    · decide +kernel
    · exact part_khlk
  · apply takeCell
    · decide +kernel
    · exact part_khll
  · apply takeCell
    · decide +kernel
    · exact part_khlm
  · apply takeCell
    · decide +kernel
    · exact part_khln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_khmd : scan (.fork initial deck) 14 f_khmd 4 4280 10823 = true := by decide +kernel
theorem part_khme : scan (.fork initial deck) 14 f_khme 4 5280 10824 = true := by decide +kernel
theorem part_khmf : scan (.fork initial deck) 14 f_khmf 4 6280 10825 = true := by decide +kernel
theorem part_khmi : scan (.fork initial deck) 14 f_khmi 4 9280 10828 = true := by decide +kernel
theorem part_khmj : scan (.fork initial deck) 14 f_khmj 4 10280 10829 = true := by decide +kernel
theorem part_khml : scan (.fork initial deck) 14 f_khml 4 12280 10831 = true := by decide +kernel
theorem part_khmm : scan (.fork initial deck) 14 f_khmm 4 13280 10832 = true := by decide +kernel
theorem part_khm : scan (.fork initial deck) 15 f_khm 3 1280 1082 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khmd
  · apply takeCell
    · decide +kernel
    · exact part_khme
  · apply takeCell
    · decide +kernel
    · exact part_khmf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khmi
  · apply takeCell
    · decide +kernel
    · exact part_khmj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khml
  · apply takeCell
    · decide +kernel
    · exact part_khmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_khng : scan (.fork initial deck) 14 f_khng 4 7380 10836 = true := by decide +kernel
theorem part_khnj : scan (.fork initial deck) 14 f_khnj 4 10380 10839 = true := by decide +kernel
theorem part_khnki : scan (.fork initial deck) 13 f_khnki 5 91380 108408 = true := by decide +kernel
theorem part_khnkj : scan (.fork initial deck) 13 f_khnkj 5 101380 108409 = true := by decide +kernel
theorem part_khnkl : scan (.fork initial deck) 13 f_khnkl 5 121380 108411 = true := by decide +kernel
theorem part_khnkm : scan (.fork initial deck) 13 f_khnkm 5 131380 108412 = true := by decide +kernel
theorem part_khnkn : scan (.fork initial deck) 13 f_khnkn 5 141380 108413 = true := by decide +kernel
theorem part_khnko : scan (.fork initial deck) 13 f_khnko 5 151380 108414 = true := by decide +kernel
theorem part_khnk : scan (.fork initial deck) 14 f_khnk 4 11380 10840 = true := by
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
    · exact part_khnki
  · apply takeCell
    · decide +kernel
    · exact part_khnkj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khnkl
  · apply takeCell
    · decide +kernel
    · exact part_khnkm
  · apply takeCell
    · decide +kernel
    · exact part_khnkn
  · apply takeCell
    · decide +kernel
    · exact part_khnko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_khnl : scan (.fork initial deck) 14 f_khnl 4 12380 10841 = true := by decide +kernel
theorem part_khnm : scan (.fork initial deck) 14 f_khnm 4 13380 10842 = true := by decide +kernel
theorem part_khnn : scan (.fork initial deck) 14 f_khnn 4 14380 10843 = true := by decide +kernel
theorem part_khnp : scan (.fork initial deck) 14 f_khnp 4 16380 10845 = true := by decide +kernel
theorem part_khn : scan (.fork initial deck) 15 f_khn 3 1380 1083 = true := by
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
    · exact part_khng
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khnj
  · apply takeCell
    · decide +kernel
    · exact part_khnk
  · apply takeCell
    · decide +kernel
    · exact part_khnl
  · apply takeCell
    · decide +kernel
    · exact part_khnm
  · apply takeCell
    · decide +kernel
    · exact part_khnn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khnp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kho : scan (.fork initial deck) 15 f_kho 3 1480 1084 = true := by decide +kernel
theorem part_khpl : scan (.fork initial deck) 14 f_khpl 4 12580 10861 = true := by decide +kernel
theorem part_khpm : scan (.fork initial deck) 14 f_khpm 4 13580 10862 = true := by decide +kernel
theorem part_khpn : scan (.fork initial deck) 14 f_khpn 4 14580 10863 = true := by decide +kernel
theorem part_khpp : scan (.fork initial deck) 14 f_khpp 4 16580 10865 = true := by decide +kernel
theorem part_khpq : scan (.fork initial deck) 14 f_khpq 4 17580 10866 = true := by decide +kernel
theorem part_khp : scan (.fork initial deck) 15 f_khp 3 1580 1085 = true := by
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
    · exact part_khpl
  · apply takeCell
    · decide +kernel
    · exact part_khpm
  · apply takeCell
    · decide +kernel
    · exact part_khpn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_khpp
  · apply takeCell
    · decide +kernel
    · exact part_khpq
  · decide +kernel
  · decide +kernel

theorem part_khq : scan (.fork initial deck) 15 f_khq 3 1680 1086 = true := by decide +kernel
theorem part_khr : scan (.fork initial deck) 15 f_khr 3 1780 1087 = true := by decide +kernel
theorem part_kh : scan (.fork initial deck) 16 f_kh 2 80 107 = true := by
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
    · exact part_khh
  · apply takeCell
    · decide +kernel
    · exact part_khi
  · apply takeCell
    · decide +kernel
    · exact part_khj
  · apply takeCell
    · decide +kernel
    · exact part_khk
  · apply takeCell
    · decide +kernel
    · exact part_khl
  · apply takeCell
    · decide +kernel
    · exact part_khm
  · apply takeCell
    · decide +kernel
    · exact part_khn
  · apply takeCell
    · decide +kernel
    · exact part_kho
  · apply takeCell
    · decide +kernel
    · exact part_khp
  · apply takeCell
    · decide +kernel
    · exact part_khq
  · apply takeCell
    · decide +kernel
    · exact part_khr
  · decide +kernel

theorem part_kia : scan (.fork initial deck) 15 f_kia 3 90 1080 = true := by decide +kernel
theorem part_kic : scan (.fork initial deck) 15 f_kic 3 290 1082 = true := by decide +kernel
theorem part_kid : scan (.fork initial deck) 15 f_kid 3 390 1083 = true := by decide +kernel
theorem part_kie : scan (.fork initial deck) 15 f_kie 3 490 1084 = true := by decide +kernel
theorem part_kii : scan (.fork initial deck) 15 f_kii 3 890 1088 = true := by decide +kernel
theorem part_kij : scan (.fork initial deck) 15 f_kij 3 990 1089 = true := by decide +kernel
theorem part_kika : scan (.fork initial deck) 14 f_kika 4 1090 10900 = true := by decide +kernel
theorem part_kikb : scan (.fork initial deck) 14 f_kikb 4 2090 10901 = true := by decide +kernel
theorem part_kikc : scan (.fork initial deck) 14 f_kikc 4 3090 10902 = true := by decide +kernel
theorem part_kikd : scan (.fork initial deck) 14 f_kikd 4 4090 10903 = true := by decide +kernel
theorem part_kike : scan (.fork initial deck) 14 f_kike 4 5090 10904 = true := by decide +kernel
theorem part_kikf : scan (.fork initial deck) 14 f_kikf 4 6090 10905 = true := by decide +kernel
theorem part_kikg : scan (.fork initial deck) 14 f_kikg 4 7090 10906 = true := by decide +kernel
theorem part_kikh : scan (.fork initial deck) 14 f_kikh 4 8090 10907 = true := by decide +kernel
theorem part_kiki : scan (.fork initial deck) 14 f_kiki 4 9090 10908 = true := by decide +kernel
theorem part_kikj : scan (.fork initial deck) 14 f_kikj 4 10090 10909 = true := by decide +kernel
theorem part_kikk : scan (.fork initial deck) 14 f_kikk 4 11090 10910 = true := by decide +kernel
theorem part_kikq : scan (.fork initial deck) 14 f_kikq 4 17090 10916 = true := by decide +kernel
theorem part_kik : scan (.fork initial deck) 15 f_kik 3 1090 1090 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kika
  · apply takeCell
    · decide +kernel
    · exact part_kikb
  · apply takeCell
    · decide +kernel
    · exact part_kikc
  · apply takeCell
    · decide +kernel
    · exact part_kikd
  · apply takeCell
    · decide +kernel
    · exact part_kike
  · apply takeCell
    · decide +kernel
    · exact part_kikf
  · apply takeCell
    · decide +kernel
    · exact part_kikg
  · apply takeCell
    · decide +kernel
    · exact part_kikh
  · apply takeCell
    · decide +kernel
    · exact part_kiki
  · apply takeCell
    · decide +kernel
    · exact part_kikj
  · apply takeCell
    · decide +kernel
    · exact part_kikk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kikq
  · decide +kernel
  · decide +kernel

theorem part_kilb : scan (.fork initial deck) 14 f_kilb 4 2190 10911 = true := by decide +kernel
theorem part_kilc : scan (.fork initial deck) 14 f_kilc 4 3190 10912 = true := by decide +kernel
theorem part_kild : scan (.fork initial deck) 14 f_kild 4 4190 10913 = true := by decide +kernel
theorem part_kile : scan (.fork initial deck) 14 f_kile 4 5190 10914 = true := by decide +kernel
theorem part_kilf : scan (.fork initial deck) 14 f_kilf 4 6190 10915 = true := by decide +kernel
theorem part_kilg : scan (.fork initial deck) 14 f_kilg 4 7190 10916 = true := by decide +kernel
theorem part_kilh : scan (.fork initial deck) 14 f_kilh 4 8190 10917 = true := by decide +kernel
theorem part_kili : scan (.fork initial deck) 14 f_kili 4 9190 10918 = true := by decide +kernel
theorem part_kilj : scan (.fork initial deck) 14 f_kilj 4 10190 10919 = true := by decide +kernel
theorem part_kilk : scan (.fork initial deck) 14 f_kilk 4 11190 10920 = true := by decide +kernel
theorem part_kil : scan (.fork initial deck) 15 f_kil 3 1190 1091 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kilb
  · apply takeCell
    · decide +kernel
    · exact part_kilc
  · apply takeCell
    · decide +kernel
    · exact part_kild
  · apply takeCell
    · decide +kernel
    · exact part_kile
  · apply takeCell
    · decide +kernel
    · exact part_kilf
  · apply takeCell
    · decide +kernel
    · exact part_kilg
  · apply takeCell
    · decide +kernel
    · exact part_kilh
  · apply takeCell
    · decide +kernel
    · exact part_kili
  · apply takeCell
    · decide +kernel
    · exact part_kilj
  · apply takeCell
    · decide +kernel
    · exact part_kilk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kima : scan (.fork initial deck) 14 f_kima 4 1290 10920 = true := by decide +kernel
theorem part_kimc : scan (.fork initial deck) 14 f_kimc 4 3290 10922 = true := by decide +kernel
theorem part_kimg : scan (.fork initial deck) 14 f_kimg 4 7290 10926 = true := by decide +kernel
theorem part_kimh : scan (.fork initial deck) 14 f_kimh 4 8290 10927 = true := by decide +kernel
theorem part_kimi : scan (.fork initial deck) 14 f_kimi 4 9290 10928 = true := by decide +kernel
theorem part_kimj : scan (.fork initial deck) 14 f_kimj 4 10290 10929 = true := by decide +kernel
theorem part_kimk : scan (.fork initial deck) 14 f_kimk 4 11290 10930 = true := by decide +kernel
theorem part_kiml : scan (.fork initial deck) 14 f_kiml 4 12290 10931 = true := by decide +kernel
theorem part_kimq : scan (.fork initial deck) 14 f_kimq 4 17290 10936 = true := by decide +kernel
theorem part_kims : scan (.fork initial deck) 14 f_kims 4 19290 10938 = true := by decide +kernel
theorem part_kim : scan (.fork initial deck) 15 f_kim 3 1290 1092 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kima
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kimc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kimg
  · apply takeCell
    · decide +kernel
    · exact part_kimh
  · apply takeCell
    · decide +kernel
    · exact part_kimi
  · apply takeCell
    · decide +kernel
    · exact part_kimj
  · apply takeCell
    · decide +kernel
    · exact part_kimk
  · apply takeCell
    · decide +kernel
    · exact part_kiml
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kimq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kims

theorem part_kinf : scan (.fork initial deck) 14 f_kinf 4 6390 10935 = true := by decide +kernel
theorem part_king : scan (.fork initial deck) 14 f_king 4 7390 10936 = true := by decide +kernel
theorem part_kinh : scan (.fork initial deck) 14 f_kinh 4 8390 10937 = true := by decide +kernel
theorem part_kini : scan (.fork initial deck) 14 f_kini 4 9390 10938 = true := by decide +kernel
theorem part_kink : scan (.fork initial deck) 14 f_kink 4 11390 10940 = true := by decide +kernel
theorem part_kin : scan (.fork initial deck) 15 f_kin 3 1390 1093 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kinf
  · apply takeCell
    · decide +kernel
    · exact part_king
  · apply takeCell
    · decide +kernel
    · exact part_kinh
  · apply takeCell
    · decide +kernel
    · exact part_kini
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kink
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kioe : scan (.fork initial deck) 14 f_kioe 4 5490 10944 = true := by decide +kernel
theorem part_kiog : scan (.fork initial deck) 14 f_kiog 4 7490 10946 = true := by decide +kernel
theorem part_kioh : scan (.fork initial deck) 14 f_kioh 4 8490 10947 = true := by decide +kernel
theorem part_kioi : scan (.fork initial deck) 14 f_kioi 4 9490 10948 = true := by decide +kernel
theorem part_kiok : scan (.fork initial deck) 14 f_kiok 4 11490 10950 = true := by decide +kernel
theorem part_kio : scan (.fork initial deck) 15 f_kio 3 1490 1094 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kioe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kiog
  · apply takeCell
    · decide +kernel
    · exact part_kioh
  · apply takeCell
    · decide +kernel
    · exact part_kioi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kiok
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kipf : scan (.fork initial deck) 14 f_kipf 4 6590 10955 = true := by decide +kernel
theorem part_kipg : scan (.fork initial deck) 14 f_kipg 4 7590 10956 = true := by decide +kernel
theorem part_kiph : scan (.fork initial deck) 14 f_kiph 4 8590 10957 = true := by decide +kernel
theorem part_kipi : scan (.fork initial deck) 14 f_kipi 4 9590 10958 = true := by decide +kernel
theorem part_kipj : scan (.fork initial deck) 14 f_kipj 4 10590 10959 = true := by decide +kernel
theorem part_kipk : scan (.fork initial deck) 14 f_kipk 4 11590 10960 = true := by decide +kernel
theorem part_kipl : scan (.fork initial deck) 14 f_kipl 4 12590 10961 = true := by decide +kernel
theorem part_kipm : scan (.fork initial deck) 14 f_kipm 4 13590 10962 = true := by decide +kernel
theorem part_kipn : scan (.fork initial deck) 14 f_kipn 4 14590 10963 = true := by decide +kernel
theorem part_kipo : scan (.fork initial deck) 14 f_kipo 4 15590 10964 = true := by decide +kernel
theorem part_kip : scan (.fork initial deck) 15 f_kip 3 1590 1095 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kipf
  · apply takeCell
    · decide +kernel
    · exact part_kipg
  · apply takeCell
    · decide +kernel
    · exact part_kiph
  · apply takeCell
    · decide +kernel
    · exact part_kipi
  · apply takeCell
    · decide +kernel
    · exact part_kipj
  · apply takeCell
    · decide +kernel
    · exact part_kipk
  · apply takeCell
    · decide +kernel
    · exact part_kipl
  · apply takeCell
    · decide +kernel
    · exact part_kipm
  · apply takeCell
    · decide +kernel
    · exact part_kipn
  · apply takeCell
    · decide +kernel
    · exact part_kipo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kiq : scan (.fork initial deck) 15 f_kiq 3 1690 1096 = true := by decide +kernel
theorem part_kir : scan (.fork initial deck) 15 f_kir 3 1790 1097 = true := by decide +kernel
theorem part_kisk : scan (.fork initial deck) 14 f_kisk 4 11890 10990 = true := by decide +kernel
theorem part_kisl : scan (.fork initial deck) 14 f_kisl 4 12890 10991 = true := by decide +kernel
theorem part_kisn : scan (.fork initial deck) 14 f_kisn 4 14890 10993 = true := by decide +kernel
theorem part_kisq : scan (.fork initial deck) 14 f_kisq 4 17890 10996 = true := by decide +kernel
theorem part_kis : scan (.fork initial deck) 15 f_kis 3 1890 1098 = true := by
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
    · exact part_kisk
  · apply takeCell
    · decide +kernel
    · exact part_kisl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kisn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kisq
  · decide +kernel
  · decide +kernel

theorem part_ki : scan (.fork initial deck) 16 f_ki 2 90 108 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kic
  · apply takeCell
    · decide +kernel
    · exact part_kid
  · apply takeCell
    · decide +kernel
    · exact part_kie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kii
  · apply takeCell
    · decide +kernel
    · exact part_kij
  · apply takeCell
    · decide +kernel
    · exact part_kik
  · apply takeCell
    · decide +kernel
    · exact part_kil
  · apply takeCell
    · decide +kernel
    · exact part_kim
  · apply takeCell
    · decide +kernel
    · exact part_kin
  · apply takeCell
    · decide +kernel
    · exact part_kio
  · apply takeCell
    · decide +kernel
    · exact part_kip
  · apply takeCell
    · decide +kernel
    · exact part_kiq
  · apply takeCell
    · decide +kernel
    · exact part_kir
  · apply takeCell
    · decide +kernel
    · exact part_kis

theorem part_kjab : scan (.fork initial deck) 14 f_kjab 4 1100 10901 = true := by decide +kernel
theorem part_kjac : scan (.fork initial deck) 14 f_kjac 4 2100 10902 = true := by decide +kernel
theorem part_kjae : scan (.fork initial deck) 14 f_kjae 4 4100 10904 = true := by decide +kernel
theorem part_kjah : scan (.fork initial deck) 14 f_kjah 4 7100 10907 = true := by decide +kernel
theorem part_kjaj : scan (.fork initial deck) 14 f_kjaj 4 9100 10909 = true := by decide +kernel
theorem part_kjak : scan (.fork initial deck) 14 f_kjak 4 10100 10910 = true := by decide +kernel
theorem part_kja : scan (.fork initial deck) 15 f_kja 3 100 1090 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjab
  · apply takeCell
    · decide +kernel
    · exact part_kjac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjae
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjaj
  · apply takeCell
    · decide +kernel
    · exact part_kjak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kjb : scan (.fork initial deck) 15 f_kjb 3 200 1091 = true := by decide +kernel
theorem part_kjc : scan (.fork initial deck) 15 f_kjc 3 300 1092 = true := by decide +kernel
theorem part_kjd : scan (.fork initial deck) 15 f_kjd 3 400 1093 = true := by decide +kernel
theorem part_kjef : scan (.fork initial deck) 14 f_kjef 4 5500 10945 = true := by decide +kernel
theorem part_kjeg : scan (.fork initial deck) 14 f_kjeg 4 6500 10946 = true := by decide +kernel
theorem part_kjeh : scan (.fork initial deck) 14 f_kjeh 4 7500 10947 = true := by decide +kernel
theorem part_kjei : scan (.fork initial deck) 14 f_kjei 4 8500 10948 = true := by decide +kernel
theorem part_kjek : scan (.fork initial deck) 14 f_kjek 4 10500 10950 = true := by decide +kernel
theorem part_kjel : scan (.fork initial deck) 14 f_kjel 4 11500 10951 = true := by decide +kernel
theorem part_kjeo : scan (.fork initial deck) 14 f_kjeo 4 14500 10954 = true := by decide +kernel
theorem part_kje : scan (.fork initial deck) 15 f_kje 3 500 1094 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjef
  · apply takeCell
    · decide +kernel
    · exact part_kjeg
  · apply takeCell
    · decide +kernel
    · exact part_kjeh
  · apply takeCell
    · decide +kernel
    · exact part_kjei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjek
  · apply takeCell
    · decide +kernel
    · exact part_kjel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjeo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kjf : scan (.fork initial deck) 15 f_kjf 3 600 1095 = true := by decide +kernel
theorem part_kjg : scan (.fork initial deck) 15 f_kjg 3 700 1096 = true := by decide +kernel
theorem part_kjh : scan (.fork initial deck) 15 f_kjh 3 800 1097 = true := by decide +kernel
theorem part_kji : scan (.fork initial deck) 15 f_kji 3 900 1098 = true := by decide +kernel
theorem part_kjja : scan (.fork initial deck) 14 f_kjja 4 1000 10990 = true := by decide +kernel
theorem part_kjjc : scan (.fork initial deck) 14 f_kjjc 4 3000 10992 = true := by decide +kernel
theorem part_kjjd : scan (.fork initial deck) 14 f_kjjd 4 4000 10993 = true := by decide +kernel
theorem part_kjje : scan (.fork initial deck) 14 f_kjje 4 5000 10994 = true := by decide +kernel
theorem part_kjjf : scan (.fork initial deck) 14 f_kjjf 4 6000 10995 = true := by decide +kernel
theorem part_kjjg : scan (.fork initial deck) 14 f_kjjg 4 7000 10996 = true := by decide +kernel
theorem part_kjjh : scan (.fork initial deck) 14 f_kjjh 4 8000 10997 = true := by decide +kernel
theorem part_kjji : scan (.fork initial deck) 14 f_kjji 4 9000 10998 = true := by decide +kernel
theorem part_kjjj : scan (.fork initial deck) 14 f_kjjj 4 10000 10999 = true := by decide +kernel
theorem part_kjjk : scan (.fork initial deck) 14 f_kjjk 4 11000 11000 = true := by decide +kernel
theorem part_kjjl : scan (.fork initial deck) 14 f_kjjl 4 12000 11001 = true := by decide +kernel
theorem part_kjj : scan (.fork initial deck) 15 f_kjj 3 1000 1099 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kjja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjjc
  · apply takeCell
    · decide +kernel
    · exact part_kjjd
  · apply takeCell
    · decide +kernel
    · exact part_kjje
  · apply takeCell
    · decide +kernel
    · exact part_kjjf
  · apply takeCell
    · decide +kernel
    · exact part_kjjg
  · apply takeCell
    · decide +kernel
    · exact part_kjjh
  · apply takeCell
    · decide +kernel
    · exact part_kjji
  · apply takeCell
    · decide +kernel
    · exact part_kjjj
  · apply takeCell
    · decide +kernel
    · exact part_kjjk
  · apply takeCell
    · decide +kernel
    · exact part_kjjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kjo : scan (.fork initial deck) 15 f_kjo 3 1500 1104 = true := by decide +kernel
theorem part_kjp : scan (.fork initial deck) 15 f_kjp 3 1600 1105 = true := by decide +kernel
theorem part_kj : scan (.fork initial deck) 16 f_kj 2 100 109 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kja
  · apply takeCell
    · decide +kernel
    · exact part_kjb
  · apply takeCell
    · decide +kernel
    · exact part_kjc
  · apply takeCell
    · decide +kernel
    · exact part_kjd
  · apply takeCell
    · decide +kernel
    · exact part_kje
  · apply takeCell
    · decide +kernel
    · exact part_kjf
  · apply takeCell
    · decide +kernel
    · exact part_kjg
  · apply takeCell
    · decide +kernel
    · exact part_kjh
  · apply takeCell
    · decide +kernel
    · exact part_kji
  · apply takeCell
    · decide +kernel
    · exact part_kjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kjo
  · apply takeCell
    · decide +kernel
    · exact part_kjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kka : scan (.fork initial deck) 15 f_kka 3 110 1100 = true := by decide +kernel
theorem part_kkcc : scan (.fork initial deck) 14 f_kkcc 4 2310 11022 = true := by decide +kernel
theorem part_kkce : scan (.fork initial deck) 14 f_kkce 4 4310 11024 = true := by decide +kernel
theorem part_kkck : scan (.fork initial deck) 14 f_kkck 4 10310 11030 = true := by decide +kernel
theorem part_kkc : scan (.fork initial deck) 15 f_kkc 3 310 1102 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkce
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kkda : scan (.fork initial deck) 14 f_kkda 4 410 11030 = true := by decide +kernel
theorem part_kkdb : scan (.fork initial deck) 14 f_kkdb 4 1410 11031 = true := by decide +kernel
theorem part_kkdc : scan (.fork initial deck) 14 f_kkdc 4 2410 11032 = true := by decide +kernel
theorem part_kkdh : scan (.fork initial deck) 14 f_kkdh 4 7410 11037 = true := by decide +kernel
theorem part_kkdj : scan (.fork initial deck) 14 f_kkdj 4 9410 11039 = true := by decide +kernel
theorem part_kkdk : scan (.fork initial deck) 14 f_kkdk 4 10410 11040 = true := by decide +kernel
theorem part_kkd : scan (.fork initial deck) 15 f_kkd 3 410 1103 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kkda
  · apply takeCell
    · decide +kernel
    · exact part_kkdb
  · apply takeCell
    · decide +kernel
    · exact part_kkdc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkdj
  · apply takeCell
    · decide +kernel
    · exact part_kkdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kke : scan (.fork initial deck) 15 f_kke 3 510 1104 = true := by decide +kernel
theorem part_kkf : scan (.fork initial deck) 15 f_kkf 3 610 1105 = true := by decide +kernel
theorem part_kkgc : scan (.fork initial deck) 14 f_kkgc 4 2710 11062 = true := by decide +kernel
theorem part_kkge : scan (.fork initial deck) 14 f_kkge 4 4710 11064 = true := by decide +kernel
theorem part_kkgk : scan (.fork initial deck) 14 f_kkgk 4 10710 11070 = true := by decide +kernel
theorem part_kkgm : scan (.fork initial deck) 14 f_kkgm 4 12710 11072 = true := by decide +kernel
theorem part_kkgs : scan (.fork initial deck) 14 f_kkgs 4 18710 11078 = true := by decide +kernel
theorem part_kkg : scan (.fork initial deck) 15 f_kkg 3 710 1106 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkge
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkgs

theorem part_kkh : scan (.fork initial deck) 15 f_kkh 3 810 1107 = true := by decide +kernel
theorem part_kkia : scan (.fork initial deck) 14 f_kkia 4 910 11080 = true := by decide +kernel
theorem part_kkii : scan (.fork initial deck) 14 f_kkii 4 8910 11088 = true := by decide +kernel
theorem part_kkik : scan (.fork initial deck) 14 f_kkik 4 10910 11090 = true := by decide +kernel
theorem part_kkim : scan (.fork initial deck) 14 f_kkim 4 12910 11092 = true := by decide +kernel
theorem part_kkio : scan (.fork initial deck) 14 f_kkio 4 14910 11094 = true := by decide +kernel
theorem part_kkis : scan (.fork initial deck) 14 f_kkis 4 18910 11098 = true := by decide +kernel
theorem part_kki : scan (.fork initial deck) 15 f_kki 3 910 1108 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kkia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkis

theorem part_kkkk : scan (.fork initial deck) 14 f_kkkk 4 11110 11110 = true := by decide +kernel
theorem part_kkkm : scan (.fork initial deck) 14 f_kkkm 4 13110 11112 = true := by decide +kernel
theorem part_kkks : scan (.fork initial deck) 14 f_kkks 4 19110 11118 = true := by decide +kernel
theorem part_kkk : scan (.fork initial deck) 15 f_kkk 3 1110 1110 = true := by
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
    · exact part_kkkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkks

theorem part_kkla : scan (.fork initial deck) 14 f_kkla 4 1210 11110 = true := by decide +kernel
theorem part_kklb : scan (.fork initial deck) 14 f_kklb 4 2210 11111 = true := by decide +kernel
theorem part_kklj : scan (.fork initial deck) 14 f_kklj 4 10210 11119 = true := by decide +kernel
theorem part_kklq : scan (.fork initial deck) 14 f_kklq 4 17210 11126 = true := by decide +kernel
theorem part_kklr : scan (.fork initial deck) 14 f_kklr 4 18210 11127 = true := by decide +kernel
theorem part_kkl : scan (.fork initial deck) 15 f_kkl 3 1210 1111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kkla
  · apply takeCell
    · decide +kernel
    · exact part_kklb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kklj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kklq
  · apply takeCell
    · decide +kernel
    · exact part_kklr
  · decide +kernel

theorem part_kkme : scan (.fork initial deck) 14 f_kkme 4 5310 11124 = true := by decide +kernel
theorem part_kkmg : scan (.fork initial deck) 14 f_kkmg 4 7310 11126 = true := by decide +kernel
theorem part_kkmk : scan (.fork initial deck) 14 f_kkmk 4 11310 11130 = true := by decide +kernel
theorem part_kkmo : scan (.fork initial deck) 14 f_kkmo 4 15310 11134 = true := by decide +kernel
theorem part_kkmp : scan (.fork initial deck) 14 f_kkmp 4 16310 11135 = true := by decide +kernel
theorem part_kkms : scan (.fork initial deck) 14 f_kkms 4 19310 11138 = true := by decide +kernel
theorem part_kkm : scan (.fork initial deck) 15 f_kkm 3 1310 1112 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkmg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkmo
  · apply takeCell
    · decide +kernel
    · exact part_kkmp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkms

theorem part_kkna : scan (.fork initial deck) 14 f_kkna 4 1410 11130 = true := by decide +kernel
theorem part_kknb : scan (.fork initial deck) 14 f_kknb 4 2410 11131 = true := by decide +kernel
theorem part_kknc : scan (.fork initial deck) 14 f_kknc 4 3410 11132 = true := by decide +kernel
theorem part_kknj : scan (.fork initial deck) 14 f_kknj 4 10410 11139 = true := by decide +kernel
theorem part_kknk : scan (.fork initial deck) 14 f_kknk 4 11410 11140 = true := by decide +kernel
theorem part_kkn : scan (.fork initial deck) 15 f_kkn 3 1410 1113 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kkna
  · apply takeCell
    · decide +kernel
    · exact part_kknb
  · apply takeCell
    · decide +kernel
    · exact part_kknc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kknj
  · apply takeCell
    · decide +kernel
    · exact part_kknk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kko : scan (.fork initial deck) 15 f_kko 3 1510 1114 = true := by decide +kernel
theorem part_kkq : scan (.fork initial deck) 15 f_kkq 3 1710 1116 = true := by decide +kernel
theorem part_kkr : scan (.fork initial deck) 15 f_kkr 3 1810 1117 = true := by decide +kernel
theorem part_kksc : scan (.fork initial deck) 14 f_kksc 4 3910 11182 = true := by decide +kernel
theorem part_kkse : scan (.fork initial deck) 14 f_kkse 4 5910 11184 = true := by decide +kernel
theorem part_kksk : scan (.fork initial deck) 14 f_kksk 4 11910 11190 = true := by decide +kernel
theorem part_kksm : scan (.fork initial deck) 14 f_kksm 4 13910 11192 = true := by decide +kernel
theorem part_kksn : scan (.fork initial deck) 14 f_kksn 4 14910 11193 = true := by decide +kernel
theorem part_kkso : scan (.fork initial deck) 14 f_kkso 4 15910 11194 = true := by decide +kernel
theorem part_kkss : scan (.fork initial deck) 14 f_kkss 4 19910 11198 = true := by decide +kernel
theorem part_kks : scan (.fork initial deck) 15 f_kks 3 1910 1118 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kksc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkse
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kksk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kksm
  · apply takeCell
    · decide +kernel
    · exact part_kksn
  · apply takeCell
    · decide +kernel
    · exact part_kkso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkss

theorem part_kk : scan (.fork initial deck) 16 f_kk 2 110 110 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkc
  · apply takeCell
    · decide +kernel
    · exact part_kkd
  · apply takeCell
    · decide +kernel
    · exact part_kke
  · apply takeCell
    · decide +kernel
    · exact part_kkf
  · apply takeCell
    · decide +kernel
    · exact part_kkg
  · apply takeCell
    · decide +kernel
    · exact part_kkh
  · apply takeCell
    · decide +kernel
    · exact part_kki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkk
  · apply takeCell
    · decide +kernel
    · exact part_kkl
  · apply takeCell
    · decide +kernel
    · exact part_kkm
  · apply takeCell
    · decide +kernel
    · exact part_kkn
  · apply takeCell
    · decide +kernel
    · exact part_kko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kkq
  · apply takeCell
    · decide +kernel
    · exact part_kkr
  · apply takeCell
    · decide +kernel
    · exact part_kks

theorem part_klae : scan (.fork initial deck) 14 f_klae 4 4120 11104 = true := by decide +kernel
theorem part_klaf : scan (.fork initial deck) 14 f_klaf 4 5120 11105 = true := by decide +kernel
theorem part_klag : scan (.fork initial deck) 14 f_klag 4 6120 11106 = true := by decide +kernel
theorem part_klam : scan (.fork initial deck) 14 f_klam 4 12120 11112 = true := by decide +kernel
theorem part_klan : scan (.fork initial deck) 14 f_klan 4 13120 11113 = true := by decide +kernel
theorem part_kla : scan (.fork initial deck) 15 f_kla 3 120 1110 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klae
  · apply takeCell
    · decide +kernel
    · exact part_klaf
  · apply takeCell
    · decide +kernel
    · exact part_klag
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klam
  · apply takeCell
    · decide +kernel
    · exact part_klan
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_klbb : scan (.fork initial deck) 14 f_klbb 4 1220 11111 = true := by decide +kernel
theorem part_klbc : scan (.fork initial deck) 14 f_klbc 4 2220 11112 = true := by decide +kernel
theorem part_klbj : scan (.fork initial deck) 14 f_klbj 4 9220 11119 = true := by decide +kernel
theorem part_klbk : scan (.fork initial deck) 14 f_klbk 4 10220 11120 = true := by decide +kernel
theorem part_klbl : scan (.fork initial deck) 14 f_klbl 4 11220 11121 = true := by decide +kernel
theorem part_klbs : scan (.fork initial deck) 14 f_klbs 4 18220 11128 = true := by decide +kernel
theorem part_klb : scan (.fork initial deck) 15 f_klb 3 220 1111 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klbb
  · apply takeCell
    · decide +kernel
    · exact part_klbc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klbj
  · apply takeCell
    · decide +kernel
    · exact part_klbk
  · apply takeCell
    · decide +kernel
    · exact part_klbl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klbs

theorem part_klc : scan (.fork initial deck) 15 f_klc 3 320 1112 = true := by decide +kernel
theorem part_kld : scan (.fork initial deck) 15 f_kld 3 420 1113 = true := by decide +kernel
theorem part_kle : scan (.fork initial deck) 15 f_kle 3 520 1114 = true := by decide +kernel
theorem part_klg : scan (.fork initial deck) 15 f_klg 3 720 1116 = true := by decide +kernel
theorem part_klhh : scan (.fork initial deck) 14 f_klhh 4 7820 11177 = true := by decide +kernel
theorem part_klhk : scan (.fork initial deck) 14 f_klhk 4 10820 11180 = true := by decide +kernel
theorem part_klhqh : scan (.fork initial deck) 13 f_klhqh 5 86820 111867 = true := by decide +kernel
theorem part_klhqi : scan (.fork initial deck) 13 f_klhqi 5 96820 111868 = true := by decide +kernel
theorem part_klhqq : scan (.fork initial deck) 13 f_klhqq 5 176820 111876 = true := by decide +kernel
theorem part_klhqr : scan (.fork initial deck) 13 f_klhqr 5 186820 111877 = true := by decide +kernel
theorem part_klhq : scan (.fork initial deck) 14 f_klhq 4 16820 11186 = true := by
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
    · exact part_klhqh
  · apply takeCell
    · decide +kernel
    · exact part_klhqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klhqq
  · apply takeCell
    · decide +kernel
    · exact part_klhqr
  · decide +kernel

theorem part_klhr : scan (.fork initial deck) 14 f_klhr 4 17820 11187 = true := by decide +kernel
theorem part_klhs : scan (.fork initial deck) 14 f_klhs 4 18820 11188 = true := by decide +kernel
theorem part_klh : scan (.fork initial deck) 15 f_klh 3 820 1117 = true := by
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
    · exact part_klhh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klhq
  · apply takeCell
    · decide +kernel
    · exact part_klhr
  · apply takeCell
    · decide +kernel
    · exact part_klhs

theorem part_klib : scan (.fork initial deck) 14 f_klib 4 1920 11181 = true := by decide +kernel
theorem part_klie : scan (.fork initial deck) 14 f_klie 4 4920 11184 = true := by decide +kernel
theorem part_klig : scan (.fork initial deck) 14 f_klig 4 6920 11186 = true := by decide +kernel
theorem part_klim : scan (.fork initial deck) 14 f_klim 4 12920 11192 = true := by decide +kernel
theorem part_klin : scan (.fork initial deck) 14 f_klin 4 13920 11193 = true := by decide +kernel
theorem part_klip : scan (.fork initial deck) 14 f_klip 4 15920 11195 = true := by decide +kernel
theorem part_kli : scan (.fork initial deck) 15 f_kli 3 920 1118 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klib
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klig
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klim
  · apply takeCell
    · decide +kernel
    · exact part_klin
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_klja : scan (.fork initial deck) 14 f_klja 4 1020 11190 = true := by decide +kernel
theorem part_kljc : scan (.fork initial deck) 14 f_kljc 4 3020 11192 = true := by decide +kernel
theorem part_klji : scan (.fork initial deck) 14 f_klji 4 9020 11198 = true := by decide +kernel
theorem part_kljjj : scan (.fork initial deck) 13 f_kljjj 5 100020 111999 = true := by decide +kernel
theorem part_kljjk : scan (.fork initial deck) 13 f_kljjk 5 110020 112000 = true := by decide +kernel
theorem part_kljjm : scan (.fork initial deck) 13 f_kljjm 5 130020 112002 = true := by decide +kernel
theorem part_kljjn : scan (.fork initial deck) 13 f_kljjn 5 140020 112003 = true := by decide +kernel
theorem part_kljj : scan (.fork initial deck) 14 f_kljj 4 10020 11199 = true := by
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
    · exact part_kljjj
  · apply takeCell
    · decide +kernel
    · exact part_kljjk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kljjm
  · apply takeCell
    · decide +kernel
    · exact part_kljjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kljk : scan (.fork initial deck) 14 f_kljk 4 11020 11200 = true := by decide +kernel
theorem part_kljl : scan (.fork initial deck) 14 f_kljl 4 12020 11201 = true := by decide +kernel
theorem part_kljm : scan (.fork initial deck) 14 f_kljm 4 13020 11202 = true := by decide +kernel
theorem part_kljn : scan (.fork initial deck) 14 f_kljn 4 14020 11203 = true := by decide +kernel
theorem part_kljq : scan (.fork initial deck) 14 f_kljq 4 17020 11206 = true := by decide +kernel
theorem part_kljr : scan (.fork initial deck) 14 f_kljr 4 18020 11207 = true := by decide +kernel
theorem part_kljs : scan (.fork initial deck) 14 f_kljs 4 19020 11208 = true := by decide +kernel
theorem part_klj : scan (.fork initial deck) 15 f_klj 3 1020 1119 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_klja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kljc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klji
  · apply takeCell
    · decide +kernel
    · exact part_kljj
  · apply takeCell
    · decide +kernel
    · exact part_kljk
  · apply takeCell
    · decide +kernel
    · exact part_kljl
  · apply takeCell
    · decide +kernel
    · exact part_kljm
  · apply takeCell
    · decide +kernel
    · exact part_kljn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kljq
  · apply takeCell
    · decide +kernel
    · exact part_kljr
  · apply takeCell
    · decide +kernel
    · exact part_kljs

theorem part_klkh : scan (.fork initial deck) 14 f_klkh 4 8120 11207 = true := by decide +kernel
theorem part_klki : scan (.fork initial deck) 14 f_klki 4 9120 11208 = true := by decide +kernel
theorem part_klkj : scan (.fork initial deck) 14 f_klkj 4 10120 11209 = true := by decide +kernel
theorem part_klkk : scan (.fork initial deck) 14 f_klkk 4 11120 11210 = true := by decide +kernel
theorem part_klkq : scan (.fork initial deck) 14 f_klkq 4 17120 11216 = true := by decide +kernel
theorem part_klkr : scan (.fork initial deck) 14 f_klkr 4 18120 11217 = true := by decide +kernel
theorem part_klks : scan (.fork initial deck) 14 f_klks 4 19120 11218 = true := by decide +kernel
theorem part_klk : scan (.fork initial deck) 15 f_klk 3 1120 1120 = true := by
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
    · exact part_klkh
  · apply takeCell
    · decide +kernel
    · exact part_klki
  · apply takeCell
    · decide +kernel
    · exact part_klkj
  · apply takeCell
    · decide +kernel
    · exact part_klkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klkq
  · apply takeCell
    · decide +kernel
    · exact part_klkr
  · apply takeCell
    · decide +kernel
    · exact part_klks

theorem part_klla : scan (.fork initial deck) 14 f_klla 4 1220 11210 = true := by decide +kernel
theorem part_klle : scan (.fork initial deck) 14 f_klle 4 5220 11214 = true := by decide +kernel
theorem part_kllf : scan (.fork initial deck) 14 f_kllf 4 6220 11215 = true := by decide +kernel
theorem part_kllg : scan (.fork initial deck) 14 f_kllg 4 7220 11216 = true := by decide +kernel
theorem part_kll : scan (.fork initial deck) 15 f_kll 3 1220 1121 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_klla
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klle
  · apply takeCell
    · decide +kernel
    · exact part_kllf
  · apply takeCell
    · decide +kernel
    · exact part_kllg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_klm : scan (.fork initial deck) 15 f_klm 3 1320 1122 = true := by decide +kernel
theorem part_klo : scan (.fork initial deck) 15 f_klo 3 1520 1124 = true := by decide +kernel
theorem part_klpb : scan (.fork initial deck) 14 f_klpb 4 2620 11251 = true := by decide +kernel
theorem part_klpl : scan (.fork initial deck) 14 f_klpl 4 12620 11261 = true := by decide +kernel
theorem part_klpm : scan (.fork initial deck) 14 f_klpm 4 13620 11262 = true := by decide +kernel
theorem part_klpp : scan (.fork initial deck) 14 f_klpp 4 16620 11265 = true := by decide +kernel
theorem part_klpq : scan (.fork initial deck) 14 f_klpq 4 17620 11266 = true := by decide +kernel
theorem part_klpr : scan (.fork initial deck) 14 f_klpr 4 18620 11267 = true := by decide +kernel
theorem part_klps : scan (.fork initial deck) 14 f_klps 4 19620 11268 = true := by decide +kernel
theorem part_klp : scan (.fork initial deck) 15 f_klp 3 1620 1125 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klpb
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
    · exact part_klpl
  · apply takeCell
    · decide +kernel
    · exact part_klpm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klpp
  · apply takeCell
    · decide +kernel
    · exact part_klpq
  · apply takeCell
    · decide +kernel
    · exact part_klpr
  · apply takeCell
    · decide +kernel
    · exact part_klps

theorem part_klqe : scan (.fork initial deck) 14 f_klqe 4 5720 11264 = true := by decide +kernel
theorem part_klqf : scan (.fork initial deck) 14 f_klqf 4 6720 11265 = true := by decide +kernel
theorem part_klqg : scan (.fork initial deck) 14 f_klqg 4 7720 11266 = true := by decide +kernel
theorem part_klqh : scan (.fork initial deck) 14 f_klqh 4 8720 11267 = true := by decide +kernel
theorem part_klqm : scan (.fork initial deck) 14 f_klqm 4 13720 11272 = true := by decide +kernel
theorem part_klqo : scan (.fork initial deck) 14 f_klqo 4 15720 11274 = true := by decide +kernel
theorem part_klq : scan (.fork initial deck) 15 f_klq 3 1720 1126 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klqe
  · apply takeCell
    · decide +kernel
    · exact part_klqf
  · apply takeCell
    · decide +kernel
    · exact part_klqg
  · apply takeCell
    · decide +kernel
    · exact part_klqh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klqo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_klrb : scan (.fork initial deck) 14 f_klrb 4 2820 11271 = true := by decide +kernel
theorem part_klrc : scan (.fork initial deck) 14 f_klrc 4 3820 11272 = true := by decide +kernel
theorem part_klrj : scan (.fork initial deck) 14 f_klrj 4 10820 11279 = true := by decide +kernel
theorem part_klrk : scan (.fork initial deck) 14 f_klrk 4 11820 11280 = true := by decide +kernel
theorem part_klrr : scan (.fork initial deck) 14 f_klrr 4 18820 11287 = true := by decide +kernel
theorem part_klrs : scan (.fork initial deck) 14 f_klrs 4 19820 11288 = true := by decide +kernel
theorem part_klr : scan (.fork initial deck) 15 f_klr 3 1820 1127 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klrb
  · apply takeCell
    · decide +kernel
    · exact part_klrc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klrj
  · apply takeCell
    · decide +kernel
    · exact part_klrk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klrr
  · apply takeCell
    · decide +kernel
    · exact part_klrs

theorem part_kl : scan (.fork initial deck) 16 f_kl 2 120 111 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kla
  · apply takeCell
    · decide +kernel
    · exact part_klb
  · apply takeCell
    · decide +kernel
    · exact part_klc
  · apply takeCell
    · decide +kernel
    · exact part_kld
  · apply takeCell
    · decide +kernel
    · exact part_kle
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klg
  · apply takeCell
    · decide +kernel
    · exact part_klh
  · apply takeCell
    · decide +kernel
    · exact part_kli
  · apply takeCell
    · decide +kernel
    · exact part_klj
  · apply takeCell
    · decide +kernel
    · exact part_klk
  · apply takeCell
    · decide +kernel
    · exact part_kll
  · apply takeCell
    · decide +kernel
    · exact part_klm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_klo
  · apply takeCell
    · decide +kernel
    · exact part_klp
  · apply takeCell
    · decide +kernel
    · exact part_klq
  · apply takeCell
    · decide +kernel
    · exact part_klr
  · decide +kernel

theorem part_kma : scan (.fork initial deck) 15 f_kma 3 130 1120 = true := by decide +kernel
theorem part_kmca : scan (.fork initial deck) 14 f_kmca 4 330 11220 = true := by decide +kernel
theorem part_kmcc : scan (.fork initial deck) 14 f_kmcc 4 2330 11222 = true := by decide +kernel
theorem part_kmck : scan (.fork initial deck) 14 f_kmck 4 10330 11230 = true := by decide +kernel
theorem part_kmc : scan (.fork initial deck) 15 f_kmc 3 330 1122 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kmea : scan (.fork initial deck) 14 f_kmea 4 530 11240 = true := by decide +kernel
theorem part_kmec : scan (.fork initial deck) 14 f_kmec 4 2530 11242 = true := by decide +kernel
theorem part_kmee : scan (.fork initial deck) 14 f_kmee 4 4530 11244 = true := by decide +kernel
theorem part_kmeg : scan (.fork initial deck) 14 f_kmeg 4 6530 11246 = true := by decide +kernel
theorem part_kmek : scan (.fork initial deck) 14 f_kmek 4 10530 11250 = true := by decide +kernel
theorem part_kmel : scan (.fork initial deck) 14 f_kmel 4 11530 11251 = true := by decide +kernel
theorem part_kmem : scan (.fork initial deck) 14 f_kmem 4 12530 11252 = true := by decide +kernel
theorem part_kmeo : scan (.fork initial deck) 14 f_kmeo 4 14530 11254 = true := by decide +kernel
theorem part_kmeq : scan (.fork initial deck) 14 f_kmeq 4 16530 11256 = true := by decide +kernel
theorem part_kmes : scan (.fork initial deck) 14 f_kmes 4 18530 11258 = true := by decide +kernel
theorem part_kme : scan (.fork initial deck) 15 f_kme 3 530 1124 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmeg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmek
  · apply takeCell
    · decide +kernel
    · exact part_kmel
  · apply takeCell
    · decide +kernel
    · exact part_kmem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmeq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmes

theorem part_kmf : scan (.fork initial deck) 15 f_kmf 3 630 1125 = true := by decide +kernel
theorem part_kmga : scan (.fork initial deck) 14 f_kmga 4 730 11260 = true := by decide +kernel
theorem part_kmgi : scan (.fork initial deck) 14 f_kmgi 4 8730 11268 = true := by decide +kernel
theorem part_kmgj : scan (.fork initial deck) 14 f_kmgj 4 9730 11269 = true := by decide +kernel
theorem part_kmgk : scan (.fork initial deck) 14 f_kmgk 4 10730 11270 = true := by decide +kernel
theorem part_kmgm : scan (.fork initial deck) 14 f_kmgm 4 12730 11272 = true := by decide +kernel
theorem part_kmgo : scan (.fork initial deck) 14 f_kmgo 4 14730 11274 = true := by decide +kernel
theorem part_kmgr : scan (.fork initial deck) 14 f_kmgr 4 17730 11277 = true := by decide +kernel
theorem part_kmgs : scan (.fork initial deck) 14 f_kmgs 4 18730 11278 = true := by decide +kernel
theorem part_kmg : scan (.fork initial deck) 15 f_kmg 3 730 1126 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmgi
  · apply takeCell
    · decide +kernel
    · exact part_kmgj
  · apply takeCell
    · decide +kernel
    · exact part_kmgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmgm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmgo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmgr
  · apply takeCell
    · decide +kernel
    · exact part_kmgs

theorem part_kmh : scan (.fork initial deck) 15 f_kmh 3 830 1127 = true := by decide +kernel
theorem part_kmia : scan (.fork initial deck) 14 f_kmia 4 930 11280 = true := by decide +kernel
theorem part_kmic : scan (.fork initial deck) 14 f_kmic 4 2930 11282 = true := by decide +kernel
theorem part_kmim : scan (.fork initial deck) 14 f_kmim 4 12930 11292 = true := by decide +kernel
theorem part_kmio : scan (.fork initial deck) 14 f_kmio 4 14930 11294 = true := by decide +kernel
theorem part_kmi : scan (.fork initial deck) 15 f_kmi 3 930 1128 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmic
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
    · exact part_kmim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kmj : scan (.fork initial deck) 15 f_kmj 3 1030 1129 = true := by decide +kernel
theorem part_kmki : scan (.fork initial deck) 14 f_kmki 4 9130 11308 = true := by decide +kernel
theorem part_kmkk : scan (.fork initial deck) 14 f_kmkk 4 11130 11310 = true := by decide +kernel
theorem part_kmkm : scan (.fork initial deck) 14 f_kmkm 4 13130 11312 = true := by decide +kernel
theorem part_kmko : scan (.fork initial deck) 14 f_kmko 4 15130 11314 = true := by decide +kernel
theorem part_kmkq : scan (.fork initial deck) 14 f_kmkq 4 17130 11316 = true := by decide +kernel
theorem part_kmks : scan (.fork initial deck) 14 f_kmks 4 19130 11318 = true := by decide +kernel
theorem part_kmk : scan (.fork initial deck) 15 f_kmk 3 1130 1130 = true := by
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
    · exact part_kmki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmkq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmks

theorem part_kml : scan (.fork initial deck) 15 f_kml 3 1230 1131 = true := by decide +kernel
theorem part_kmme : scan (.fork initial deck) 14 f_kmme 4 5330 11324 = true := by decide +kernel
theorem part_kmmj : scan (.fork initial deck) 14 f_kmmj 4 10330 11329 = true := by decide +kernel
theorem part_kmmk : scan (.fork initial deck) 14 f_kmmk 4 11330 11330 = true := by decide +kernel
theorem part_kmmm : scan (.fork initial deck) 14 f_kmmm 4 13330 11332 = true := by decide +kernel
theorem part_kmmo : scan (.fork initial deck) 14 f_kmmo 4 15330 11334 = true := by decide +kernel
theorem part_kmmp : scan (.fork initial deck) 14 f_kmmp 4 16330 11335 = true := by decide +kernel
theorem part_kmmq : scan (.fork initial deck) 14 f_kmmq 4 17330 11336 = true := by decide +kernel
theorem part_kmms : scan (.fork initial deck) 14 f_kmms 4 19330 11338 = true := by decide +kernel
theorem part_kmm : scan (.fork initial deck) 15 f_kmm 3 1330 1132 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmmj
  · apply takeCell
    · decide +kernel
    · exact part_kmmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmmm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmmo
  · apply takeCell
    · decide +kernel
    · exact part_kmmp
  · apply takeCell
    · decide +kernel
    · exact part_kmmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmms

theorem part_kmna : scan (.fork initial deck) 14 f_kmna 4 1430 11330 = true := by decide +kernel
theorem part_kmnb : scan (.fork initial deck) 14 f_kmnb 4 2430 11331 = true := by decide +kernel
theorem part_kmnc : scan (.fork initial deck) 14 f_kmnc 4 3430 11332 = true := by decide +kernel
theorem part_kmnd : scan (.fork initial deck) 14 f_kmnd 4 4430 11333 = true := by decide +kernel
theorem part_kmne : scan (.fork initial deck) 14 f_kmne 4 5430 11334 = true := by decide +kernel
theorem part_kmnf : scan (.fork initial deck) 14 f_kmnf 4 6430 11335 = true := by decide +kernel
theorem part_kmnj : scan (.fork initial deck) 14 f_kmnj 4 10430 11339 = true := by decide +kernel
theorem part_kmnl : scan (.fork initial deck) 14 f_kmnl 4 12430 11341 = true := by decide +kernel
theorem part_kmn : scan (.fork initial deck) 15 f_kmn 3 1430 1133 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmna
  · apply takeCell
    · decide +kernel
    · exact part_kmnb
  · apply takeCell
    · decide +kernel
    · exact part_kmnc
  · apply takeCell
    · decide +kernel
    · exact part_kmnd
  · apply takeCell
    · decide +kernel
    · exact part_kmne
  · apply takeCell
    · decide +kernel
    · exact part_kmnf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmnj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmnl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kmoa : scan (.fork initial deck) 14 f_kmoa 4 1530 11340 = true := by decide +kernel
theorem part_kmog : scan (.fork initial deck) 14 f_kmog 4 7530 11346 = true := by decide +kernel
theorem part_kmoi : scan (.fork initial deck) 14 f_kmoi 4 9530 11348 = true := by decide +kernel
theorem part_kmoj : scan (.fork initial deck) 14 f_kmoj 4 10530 11349 = true := by decide +kernel
theorem part_kmom : scan (.fork initial deck) 14 f_kmom 4 13530 11352 = true := by decide +kernel
theorem part_kmoo : scan (.fork initial deck) 14 f_kmoo 4 15530 11354 = true := by decide +kernel
theorem part_kmoq : scan (.fork initial deck) 14 f_kmoq 4 17530 11356 = true := by decide +kernel
theorem part_kmos : scan (.fork initial deck) 14 f_kmos 4 19530 11358 = true := by decide +kernel
theorem part_kmo : scan (.fork initial deck) 15 f_kmo 3 1530 1134 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmoa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmog
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmoi
  · apply takeCell
    · decide +kernel
    · exact part_kmoj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmos

theorem part_kmpd : scan (.fork initial deck) 14 f_kmpd 4 4630 11353 = true := by decide +kernel
theorem part_kmpe : scan (.fork initial deck) 14 f_kmpe 4 5630 11354 = true := by decide +kernel
theorem part_kmpj : scan (.fork initial deck) 14 f_kmpj 4 10630 11359 = true := by decide +kernel
theorem part_kmpl : scan (.fork initial deck) 14 f_kmpl 4 12630 11361 = true := by decide +kernel
theorem part_kmpm : scan (.fork initial deck) 14 f_kmpm 4 13630 11362 = true := by decide +kernel
theorem part_kmp : scan (.fork initial deck) 15 f_kmp 3 1630 1135 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmpd
  · apply takeCell
    · decide +kernel
    · exact part_kmpe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmpl
  · apply takeCell
    · decide +kernel
    · exact part_kmpm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kmqa : scan (.fork initial deck) 14 f_kmqa 4 1730 11360 = true := by decide +kernel
theorem part_kmqb : scan (.fork initial deck) 14 f_kmqb 4 2730 11361 = true := by decide +kernel
theorem part_kmqc : scan (.fork initial deck) 14 f_kmqc 4 3730 11362 = true := by decide +kernel
theorem part_kmqk : scan (.fork initial deck) 14 f_kmqk 4 11730 11370 = true := by decide +kernel
theorem part_kmqm : scan (.fork initial deck) 14 f_kmqm 4 13730 11372 = true := by decide +kernel
theorem part_kmqo : scan (.fork initial deck) 14 f_kmqo 4 15730 11374 = true := by decide +kernel
theorem part_kmqp : scan (.fork initial deck) 14 f_kmqp 4 16730 11375 = true := by decide +kernel
theorem part_kmq : scan (.fork initial deck) 15 f_kmq 3 1730 1136 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kmqa
  · apply takeCell
    · decide +kernel
    · exact part_kmqb
  · apply takeCell
    · decide +kernel
    · exact part_kmqc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmqo
  · apply takeCell
    · decide +kernel
    · exact part_kmqp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kmr : scan (.fork initial deck) 15 f_kmr 3 1830 1137 = true := by decide +kernel
theorem part_kmse : scan (.fork initial deck) 14 f_kmse 4 5930 11384 = true := by decide +kernel
theorem part_kmsg : scan (.fork initial deck) 14 f_kmsg 4 7930 11386 = true := by decide +kernel
theorem part_kmsh : scan (.fork initial deck) 14 f_kmsh 4 8930 11387 = true := by decide +kernel
theorem part_kmsi : scan (.fork initial deck) 14 f_kmsi 4 9930 11388 = true := by decide +kernel
theorem part_kmsn : scan (.fork initial deck) 14 f_kmsn 4 14930 11393 = true := by decide +kernel
theorem part_kmsq : scan (.fork initial deck) 14 f_kmsq 4 17930 11396 = true := by decide +kernel
theorem part_kmss : scan (.fork initial deck) 14 f_kmss 4 19930 11398 = true := by decide +kernel
theorem part_kms : scan (.fork initial deck) 15 f_kms 3 1930 1138 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmse
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmsg
  · apply takeCell
    · decide +kernel
    · exact part_kmsh
  · apply takeCell
    · decide +kernel
    · exact part_kmsi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmsn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmsq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmss

theorem part_km : scan (.fork initial deck) 16 f_km 2 130 112 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kma
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kme
  · apply takeCell
    · decide +kernel
    · exact part_kmf
  · apply takeCell
    · decide +kernel
    · exact part_kmg
  · apply takeCell
    · decide +kernel
    · exact part_kmh
  · apply takeCell
    · decide +kernel
    · exact part_kmi
  · apply takeCell
    · decide +kernel
    · exact part_kmj
  · apply takeCell
    · decide +kernel
    · exact part_kmk
  · apply takeCell
    · decide +kernel
    · exact part_kml
  · apply takeCell
    · decide +kernel
    · exact part_kmm
  · apply takeCell
    · decide +kernel
    · exact part_kmn
  · apply takeCell
    · decide +kernel
    · exact part_kmo
  · apply takeCell
    · decide +kernel
    · exact part_kmp
  · apply takeCell
    · decide +kernel
    · exact part_kmq
  · apply takeCell
    · decide +kernel
    · exact part_kmr
  · apply takeCell
    · decide +kernel
    · exact part_kms

theorem part_kna : scan (.fork initial deck) 15 f_kna 3 140 1130 = true := by decide +kernel
theorem part_knba : scan (.fork initial deck) 14 f_knba 4 240 11310 = true := by decide +kernel
theorem part_knbb : scan (.fork initial deck) 14 f_knbb 4 1240 11311 = true := by decide +kernel
theorem part_knbe : scan (.fork initial deck) 14 f_knbe 4 4240 11314 = true := by decide +kernel
theorem part_knbf : scan (.fork initial deck) 14 f_knbf 4 5240 11315 = true := by decide +kernel
theorem part_knbg : scan (.fork initial deck) 14 f_knbg 4 6240 11316 = true := by decide +kernel
theorem part_knbj : scan (.fork initial deck) 14 f_knbj 4 9240 11319 = true := by decide +kernel
theorem part_knbk : scan (.fork initial deck) 14 f_knbk 4 10240 11320 = true := by decide +kernel
theorem part_knbn : scan (.fork initial deck) 14 f_knbn 4 13240 11323 = true := by decide +kernel
theorem part_knbs : scan (.fork initial deck) 14 f_knbs 4 18240 11328 = true := by decide +kernel
theorem part_knb : scan (.fork initial deck) 15 f_knb 3 240 1131 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_knba
  · apply takeCell
    · decide +kernel
    · exact part_knbb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knbe
  · apply takeCell
    · decide +kernel
    · exact part_knbf
  · apply takeCell
    · decide +kernel
    · exact part_knbg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knbj
  · apply takeCell
    · decide +kernel
    · exact part_knbk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knbn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knbs

theorem part_kncc : scan (.fork initial deck) 14 f_kncc 4 2340 11322 = true := by decide +kernel
theorem part_knch : scan (.fork initial deck) 14 f_knch 4 7340 11327 = true := by decide +kernel
theorem part_kncj : scan (.fork initial deck) 14 f_kncj 4 9340 11329 = true := by decide +kernel
theorem part_kncs : scan (.fork initial deck) 14 f_kncs 4 18340 11338 = true := by decide +kernel
theorem part_knc : scan (.fork initial deck) 15 f_knc 3 340 1132 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kncc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kncj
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
    · exact part_kncs

theorem part_kndd : scan (.fork initial deck) 14 f_kndd 4 3440 11333 = true := by decide +kernel
theorem part_knde : scan (.fork initial deck) 14 f_knde 4 4440 11334 = true := by decide +kernel
theorem part_kndf : scan (.fork initial deck) 14 f_kndf 4 5440 11335 = true := by decide +kernel
theorem part_kndg : scan (.fork initial deck) 14 f_kndg 4 6440 11336 = true := by decide +kernel
theorem part_kndl : scan (.fork initial deck) 14 f_kndl 4 11440 11341 = true := by decide +kernel
theorem part_kndm : scan (.fork initial deck) 14 f_kndm 4 12440 11342 = true := by decide +kernel
theorem part_kndo : scan (.fork initial deck) 14 f_kndo 4 14440 11344 = true := by decide +kernel
theorem part_knd : scan (.fork initial deck) 15 f_knd 3 440 1133 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kndd
  · apply takeCell
    · decide +kernel
    · exact part_knde
  · apply takeCell
    · decide +kernel
    · exact part_kndf
  · apply takeCell
    · decide +kernel
    · exact part_kndg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kndl
  · apply takeCell
    · decide +kernel
    · exact part_kndm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kndo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kned : scan (.fork initial deck) 14 f_kned 4 3540 11343 = true := by decide +kernel
theorem part_knej : scan (.fork initial deck) 14 f_knej 4 9540 11349 = true := by decide +kernel
theorem part_knel : scan (.fork initial deck) 14 f_knel 4 11540 11351 = true := by decide +kernel
theorem part_kne : scan (.fork initial deck) 15 f_kne 3 540 1134 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kned
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_knf : scan (.fork initial deck) 15 f_knf 3 640 1135 = true := by decide +kernel
theorem part_knh : scan (.fork initial deck) 15 f_knh 3 840 1137 = true := by decide +kernel
theorem part_kni : scan (.fork initial deck) 15 f_kni 3 940 1138 = true := by decide +kernel
theorem part_knjb : scan (.fork initial deck) 14 f_knjb 4 2040 11391 = true := by decide +kernel
theorem part_knjc : scan (.fork initial deck) 14 f_knjc 4 3040 11392 = true := by decide +kernel
theorem part_knjg : scan (.fork initial deck) 14 f_knjg 4 7040 11396 = true := by decide +kernel
theorem part_knjl : scan (.fork initial deck) 14 f_knjl 4 12040 11401 = true := by decide +kernel
theorem part_knjm : scan (.fork initial deck) 14 f_knjm 4 13040 11402 = true := by decide +kernel
theorem part_knjn : scan (.fork initial deck) 14 f_knjn 4 14040 11403 = true := by decide +kernel
theorem part_knjo : scan (.fork initial deck) 14 f_knjo 4 15040 11404 = true := by decide +kernel
theorem part_knjp : scan (.fork initial deck) 14 f_knjp 4 16040 11405 = true := by decide +kernel
theorem part_knjq : scan (.fork initial deck) 14 f_knjq 4 17040 11406 = true := by decide +kernel
theorem part_knj : scan (.fork initial deck) 15 f_knj 3 1040 1139 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knjb
  · apply takeCell
    · decide +kernel
    · exact part_knjc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knjg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knjl
  · apply takeCell
    · decide +kernel
    · exact part_knjm
  · apply takeCell
    · decide +kernel
    · exact part_knjn
  · apply takeCell
    · decide +kernel
    · exact part_knjo
  · apply takeCell
    · decide +kernel
    · exact part_knjp
  · apply takeCell
    · decide +kernel
    · exact part_knjq
  · decide +kernel
  · decide +kernel

theorem part_knkb : scan (.fork initial deck) 14 f_knkb 4 2140 11401 = true := by decide +kernel
theorem part_knkg : scan (.fork initial deck) 14 f_knkg 4 7140 11406 = true := by decide +kernel
theorem part_knkh : scan (.fork initial deck) 14 f_knkh 4 8140 11407 = true := by decide +kernel
theorem part_knki : scan (.fork initial deck) 14 f_knki 4 9140 11408 = true := by decide +kernel
theorem part_knkj : scan (.fork initial deck) 14 f_knkj 4 10140 11409 = true := by decide +kernel
theorem part_knkk : scan (.fork initial deck) 14 f_knkk 4 11140 11410 = true := by decide +kernel
theorem part_knko : scan (.fork initial deck) 14 f_knko 4 15140 11414 = true := by decide +kernel
theorem part_knkp : scan (.fork initial deck) 14 f_knkp 4 16140 11415 = true := by decide +kernel
theorem part_knkr : scan (.fork initial deck) 14 f_knkr 4 18140 11417 = true := by decide +kernel
theorem part_knks : scan (.fork initial deck) 14 f_knks 4 19140 11418 = true := by decide +kernel
theorem part_knk : scan (.fork initial deck) 15 f_knk 3 1140 1140 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knkb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knkg
  · apply takeCell
    · decide +kernel
    · exact part_knkh
  · apply takeCell
    · decide +kernel
    · exact part_knki
  · apply takeCell
    · decide +kernel
    · exact part_knkj
  · apply takeCell
    · decide +kernel
    · exact part_knkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knko
  · apply takeCell
    · decide +kernel
    · exact part_knkp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knkr
  · apply takeCell
    · decide +kernel
    · exact part_knks

theorem part_knlc : scan (.fork initial deck) 14 f_knlc 4 3240 11412 = true := by decide +kernel
theorem part_knld : scan (.fork initial deck) 14 f_knld 4 4240 11413 = true := by decide +kernel
theorem part_knle : scan (.fork initial deck) 14 f_knle 4 5240 11414 = true := by decide +kernel
theorem part_knlf : scan (.fork initial deck) 14 f_knlf 4 6240 11415 = true := by decide +kernel
theorem part_knll : scan (.fork initial deck) 14 f_knll 4 12240 11421 = true := by decide +kernel
theorem part_knlmc : scan (.fork initial deck) 13 f_knlmc 5 33240 114222 = true := by decide +kernel
theorem part_knlmk : scan (.fork initial deck) 13 f_knlmk 5 113240 114230 = true := by decide +kernel
theorem part_knlml : scan (.fork initial deck) 13 f_knlml 5 123240 114231 = true := by decide +kernel
theorem part_knlmm : scan (.fork initial deck) 13 f_knlmm 5 133240 114232 = true := by decide +kernel
theorem part_knlm : scan (.fork initial deck) 14 f_knlm 4 13240 11422 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knlmc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knlmk
  · apply takeCell
    · decide +kernel
    · exact part_knlml
  · apply takeCell
    · decide +kernel
    · exact part_knlmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_knln : scan (.fork initial deck) 14 f_knln 4 14240 11423 = true := by decide +kernel
theorem part_knlo : scan (.fork initial deck) 14 f_knlo 4 15240 11424 = true := by decide +kernel
theorem part_knl : scan (.fork initial deck) 15 f_knl 3 1240 1141 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knlc
  · apply takeCell
    · decide +kernel
    · exact part_knld
  · apply takeCell
    · decide +kernel
    · exact part_knle
  · apply takeCell
    · decide +kernel
    · exact part_knlf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knll
  · apply takeCell
    · decide +kernel
    · exact part_knlm
  · apply takeCell
    · decide +kernel
    · exact part_knln
  · apply takeCell
    · decide +kernel
    · exact part_knlo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_knmc : scan (.fork initial deck) 14 f_knmc 4 3340 11422 = true := by decide +kernel
theorem part_knmd : scan (.fork initial deck) 14 f_knmd 4 4340 11423 = true := by decide +kernel
theorem part_knmj : scan (.fork initial deck) 14 f_knmj 4 10340 11429 = true := by decide +kernel
theorem part_knmk : scan (.fork initial deck) 14 f_knmk 4 11340 11430 = true := by decide +kernel
theorem part_knml : scan (.fork initial deck) 14 f_knml 4 12340 11431 = true := by decide +kernel
theorem part_knmm : scan (.fork initial deck) 14 f_knmm 4 13340 11432 = true := by decide +kernel
theorem part_knm : scan (.fork initial deck) 15 f_knm 3 1340 1142 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knmc
  · apply takeCell
    · decide +kernel
    · exact part_knmd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knmj
  · apply takeCell
    · decide +kernel
    · exact part_knmk
  · apply takeCell
    · decide +kernel
    · exact part_knml
  · apply takeCell
    · decide +kernel
    · exact part_knmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_knn : scan (.fork initial deck) 15 f_knn 3 1440 1143 = true := by decide +kernel
theorem part_kn : scan (.fork initial deck) 16 f_kn 2 140 113 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kna
  · apply takeCell
    · decide +kernel
    · exact part_knb
  · apply takeCell
    · decide +kernel
    · exact part_knc
  · apply takeCell
    · decide +kernel
    · exact part_knd
  · apply takeCell
    · decide +kernel
    · exact part_kne
  · apply takeCell
    · decide +kernel
    · exact part_knf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_knh
  · apply takeCell
    · decide +kernel
    · exact part_kni
  · apply takeCell
    · decide +kernel
    · exact part_knj
  · apply takeCell
    · decide +kernel
    · exact part_knk
  · apply takeCell
    · decide +kernel
    · exact part_knl
  · apply takeCell
    · decide +kernel
    · exact part_knm
  · apply takeCell
    · decide +kernel
    · exact part_knn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_koaa : scan (.fork initial deck) 14 f_koaa 4 150 11400 = true := by decide +kernel
theorem part_koac : scan (.fork initial deck) 14 f_koac 4 2150 11402 = true := by decide +kernel
theorem part_koad : scan (.fork initial deck) 14 f_koad 4 3150 11403 = true := by decide +kernel
theorem part_koag : scan (.fork initial deck) 14 f_koag 4 6150 11406 = true := by decide +kernel
theorem part_koaj : scan (.fork initial deck) 14 f_koaj 4 9150 11409 = true := by decide +kernel
theorem part_koak : scan (.fork initial deck) 14 f_koak 4 10150 11410 = true := by decide +kernel
theorem part_koam : scan (.fork initial deck) 14 f_koam 4 12150 11412 = true := by decide +kernel
theorem part_koaq : scan (.fork initial deck) 14 f_koaq 4 16150 11416 = true := by decide +kernel
theorem part_koas : scan (.fork initial deck) 14 f_koas 4 18150 11418 = true := by decide +kernel
theorem part_koa : scan (.fork initial deck) 15 f_koa 3 150 1140 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_koaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koac
  · apply takeCell
    · decide +kernel
    · exact part_koad
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koag
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koaj
  · apply takeCell
    · decide +kernel
    · exact part_koak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koas

theorem part_koba : scan (.fork initial deck) 14 f_koba 4 250 11410 = true := by decide +kernel
theorem part_kobi : scan (.fork initial deck) 14 f_kobi 4 8250 11418 = true := by decide +kernel
theorem part_kobo : scan (.fork initial deck) 14 f_kobo 4 14250 11424 = true := by decide +kernel
theorem part_kobq : scan (.fork initial deck) 14 f_kobq 4 16250 11426 = true := by decide +kernel
theorem part_kobr : scan (.fork initial deck) 14 f_kobr 4 17250 11427 = true := by decide +kernel
theorem part_kob : scan (.fork initial deck) 15 f_kob 3 250 1141 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_koba
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kobi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kobo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kobq
  · apply takeCell
    · decide +kernel
    · exact part_kobr
  · decide +kernel

theorem part_kocg : scan (.fork initial deck) 14 f_kocg 4 6350 11426 = true := by decide +kernel
theorem part_koci : scan (.fork initial deck) 14 f_koci 4 8350 11428 = true := by decide +kernel
theorem part_koco : scan (.fork initial deck) 14 f_koco 4 14350 11434 = true := by decide +kernel
theorem part_kocq : scan (.fork initial deck) 14 f_kocq 4 16350 11436 = true := by decide +kernel
theorem part_kocs : scan (.fork initial deck) 14 f_kocs 4 18350 11438 = true := by decide +kernel
theorem part_koc : scan (.fork initial deck) 15 f_koc 3 350 1142 = true := by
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
    · exact part_kocg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koco
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kocq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kocs

theorem part_kod : scan (.fork initial deck) 15 f_kod 3 450 1143 = true := by decide +kernel
theorem part_koea : scan (.fork initial deck) 14 f_koea 4 550 11440 = true := by decide +kernel
theorem part_koec : scan (.fork initial deck) 14 f_koec 4 2550 11442 = true := by decide +kernel
theorem part_koee : scan (.fork initial deck) 14 f_koee 4 4550 11444 = true := by decide +kernel
theorem part_koef : scan (.fork initial deck) 14 f_koef 4 5550 11445 = true := by decide +kernel
theorem part_koeg : scan (.fork initial deck) 14 f_koeg 4 6550 11446 = true := by decide +kernel
theorem part_koei : scan (.fork initial deck) 14 f_koei 4 8550 11448 = true := by decide +kernel
theorem part_koek : scan (.fork initial deck) 14 f_koek 4 10550 11450 = true := by decide +kernel
theorem part_koem : scan (.fork initial deck) 14 f_koem 4 12550 11452 = true := by decide +kernel
theorem part_koeo : scan (.fork initial deck) 14 f_koeo 4 14550 11454 = true := by decide +kernel
theorem part_koep : scan (.fork initial deck) 14 f_koep 4 15550 11455 = true := by decide +kernel
theorem part_koeq : scan (.fork initial deck) 14 f_koeq 4 16550 11456 = true := by decide +kernel
theorem part_koes : scan (.fork initial deck) 14 f_koes 4 18550 11458 = true := by decide +kernel
theorem part_koe : scan (.fork initial deck) 15 f_koe 3 550 1144 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_koea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koee
  · apply takeCell
    · decide +kernel
    · exact part_koef
  · apply takeCell
    · decide +kernel
    · exact part_koeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koeo
  · apply takeCell
    · decide +kernel
    · exact part_koep
  · apply takeCell
    · decide +kernel
    · exact part_koeq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koes

theorem part_kof : scan (.fork initial deck) 15 f_kof 3 650 1145 = true := by decide +kernel
theorem part_kogc : scan (.fork initial deck) 14 f_kogc 4 2750 11462 = true := by decide +kernel
theorem part_koge : scan (.fork initial deck) 14 f_koge 4 4750 11464 = true := by decide +kernel
theorem part_kogg : scan (.fork initial deck) 14 f_kogg 4 6750 11466 = true := by decide +kernel
theorem part_kogh : scan (.fork initial deck) 14 f_kogh 4 7750 11467 = true := by decide +kernel
theorem part_kogi : scan (.fork initial deck) 14 f_kogi 4 8750 11468 = true := by decide +kernel
theorem part_kogk : scan (.fork initial deck) 14 f_kogk 4 10750 11470 = true := by decide +kernel
theorem part_kogm : scan (.fork initial deck) 14 f_kogm 4 12750 11472 = true := by decide +kernel
theorem part_kog : scan (.fork initial deck) 15 f_kog 3 750 1146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kogc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kogg
  · apply takeCell
    · decide +kernel
    · exact part_kogh
  · apply takeCell
    · decide +kernel
    · exact part_kogi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kogk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kogm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_koh : scan (.fork initial deck) 15 f_koh 3 850 1147 = true := by decide +kernel
theorem part_koie : scan (.fork initial deck) 14 f_koie 4 4950 11484 = true := by decide +kernel
theorem part_koif : scan (.fork initial deck) 14 f_koif 4 5950 11485 = true := by decide +kernel
theorem part_koig : scan (.fork initial deck) 14 f_koig 4 6950 11486 = true := by decide +kernel
theorem part_koii : scan (.fork initial deck) 14 f_koii 4 8950 11488 = true := by decide +kernel
theorem part_koik : scan (.fork initial deck) 14 f_koik 4 10950 11490 = true := by decide +kernel
theorem part_koil : scan (.fork initial deck) 14 f_koil 4 11950 11491 = true := by decide +kernel
theorem part_koim : scan (.fork initial deck) 14 f_koim 4 12950 11492 = true := by decide +kernel
theorem part_koioj : scan (.fork initial deck) 13 f_koioj 5 104950 114949 = true := by decide +kernel
theorem part_koiok : scan (.fork initial deck) 13 f_koiok 5 114950 114950 = true := by decide +kernel
theorem part_koiom : scan (.fork initial deck) 13 f_koiom 5 134950 114952 = true := by decide +kernel
theorem part_koio : scan (.fork initial deck) 14 f_koio 4 14950 11494 = true := by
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
    · exact part_koioj
  · apply takeCell
    · decide +kernel
    · exact part_koiok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koiom
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_koip : scan (.fork initial deck) 14 f_koip 4 15950 11495 = true := by decide +kernel
theorem part_koiq : scan (.fork initial deck) 14 f_koiq 4 16950 11496 = true := by decide +kernel
theorem part_kois : scan (.fork initial deck) 14 f_kois 4 18950 11498 = true := by decide +kernel
theorem part_koi : scan (.fork initial deck) 15 f_koi 3 950 1148 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koie
  · apply takeCell
    · decide +kernel
    · exact part_koif
  · apply takeCell
    · decide +kernel
    · exact part_koig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koik
  · apply takeCell
    · decide +kernel
    · exact part_koil
  · apply takeCell
    · decide +kernel
    · exact part_koim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koio
  · apply takeCell
    · decide +kernel
    · exact part_koip
  · apply takeCell
    · decide +kernel
    · exact part_koiq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kois

theorem part_kojd : scan (.fork initial deck) 14 f_kojd 4 4050 11493 = true := by decide +kernel
theorem part_kojj : scan (.fork initial deck) 14 f_kojj 4 10050 11499 = true := by decide +kernel
theorem part_koj : scan (.fork initial deck) 15 f_koj 3 1050 1149 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kojd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kojj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_koka : scan (.fork initial deck) 14 f_koka 4 1150 11500 = true := by decide +kernel
theorem part_kokg : scan (.fork initial deck) 14 f_kokg 4 7150 11506 = true := by decide +kernel
theorem part_koki : scan (.fork initial deck) 14 f_koki 4 9150 11508 = true := by decide +kernel
theorem part_kokk : scan (.fork initial deck) 14 f_kokk 4 11150 11510 = true := by decide +kernel
theorem part_kokm : scan (.fork initial deck) 14 f_kokm 4 13150 11512 = true := by decide +kernel
theorem part_kokn : scan (.fork initial deck) 14 f_kokn 4 14150 11513 = true := by decide +kernel
theorem part_koko : scan (.fork initial deck) 14 f_koko 4 15150 11514 = true := by decide +kernel
theorem part_kokp : scan (.fork initial deck) 14 f_kokp 4 16150 11515 = true := by decide +kernel
theorem part_kokq : scan (.fork initial deck) 14 f_kokq 4 17150 11516 = true := by decide +kernel
theorem part_kok : scan (.fork initial deck) 15 f_kok 3 1150 1150 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_koka
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kokg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kokk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kokm
  · apply takeCell
    · decide +kernel
    · exact part_kokn
  · apply takeCell
    · decide +kernel
    · exact part_koko
  · apply takeCell
    · decide +kernel
    · exact part_kokp
  · apply takeCell
    · decide +kernel
    · exact part_kokq
  · decide +kernel
  · decide +kernel

theorem part_kolb : scan (.fork initial deck) 14 f_kolb 4 2250 11511 = true := by decide +kernel
theorem part_kolc : scan (.fork initial deck) 14 f_kolc 4 3250 11512 = true := by decide +kernel
theorem part_kold : scan (.fork initial deck) 14 f_kold 4 4250 11513 = true := by decide +kernel
theorem part_kolf : scan (.fork initial deck) 14 f_kolf 4 6250 11515 = true := by decide +kernel
theorem part_kolj : scan (.fork initial deck) 14 f_kolj 4 10250 11519 = true := by decide +kernel
theorem part_kol : scan (.fork initial deck) 15 f_kol 3 1250 1151 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kolb
  · apply takeCell
    · decide +kernel
    · exact part_kolc
  · apply takeCell
    · decide +kernel
    · exact part_kold
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kolf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kolj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_komi : scan (.fork initial deck) 14 f_komi 4 9350 11528 = true := by decide +kernel
theorem part_komkc : scan (.fork initial deck) 13 f_komkc 5 31350 115302 = true := by decide +kernel
theorem part_komkg : scan (.fork initial deck) 13 f_komkg 5 71350 115306 = true := by decide +kernel
theorem part_komkk : scan (.fork initial deck) 13 f_komkk 5 111350 115310 = true := by decide +kernel
theorem part_komkl : scan (.fork initial deck) 13 f_komkl 5 121350 115311 = true := by decide +kernel
theorem part_komkm : scan (.fork initial deck) 13 f_komkm 5 131350 115312 = true := by decide +kernel
theorem part_komk : scan (.fork initial deck) 14 f_komk 4 11350 11530 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komkk
  · apply takeCell
    · decide +kernel
    · exact part_komkl
  · apply takeCell
    · decide +kernel
    · exact part_komkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_komm : scan (.fork initial deck) 14 f_komm 4 13350 11532 = true := by decide +kernel
theorem part_komok : scan (.fork initial deck) 13 f_komok 5 115350 115350 = true := by decide +kernel
theorem part_komom : scan (.fork initial deck) 13 f_komom 5 135350 115352 = true := by decide +kernel
theorem part_komo : scan (.fork initial deck) 14 f_komo 4 15350 11534 = true := by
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
    · exact part_komok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komom
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_komp : scan (.fork initial deck) 14 f_komp 4 16350 11535 = true := by decide +kernel
theorem part_komqi : scan (.fork initial deck) 13 f_komqi 5 97350 115368 = true := by decide +kernel
theorem part_komqm : scan (.fork initial deck) 13 f_komqm 5 137350 115372 = true := by decide +kernel
theorem part_komqp : scan (.fork initial deck) 13 f_komqp 5 167350 115375 = true := by decide +kernel
theorem part_komqq : scan (.fork initial deck) 13 f_komqq 5 177350 115376 = true := by decide +kernel
theorem part_komq : scan (.fork initial deck) 14 f_komq 4 17350 11536 = true := by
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
    · exact part_komqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komqm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komqp
  · apply takeCell
    · decide +kernel
    · exact part_komqq
  · decide +kernel
  · decide +kernel

theorem part_komr : scan (.fork initial deck) 14 f_komr 4 18350 11537 = true := by decide +kernel
theorem part_koms : scan (.fork initial deck) 14 f_koms 4 19350 11538 = true := by decide +kernel
theorem part_kom : scan (.fork initial deck) 15 f_kom 3 1350 1152 = true := by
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
    · exact part_komi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_komo
  · apply takeCell
    · decide +kernel
    · exact part_komp
  · apply takeCell
    · decide +kernel
    · exact part_komq
  · apply takeCell
    · decide +kernel
    · exact part_komr
  · apply takeCell
    · decide +kernel
    · exact part_koms

theorem part_konb : scan (.fork initial deck) 14 f_konb 4 2450 11531 = true := by decide +kernel
theorem part_kond : scan (.fork initial deck) 14 f_kond 4 4450 11533 = true := by decide +kernel
theorem part_konfb : scan (.fork initial deck) 13 f_konfb 5 16450 115351 = true := by decide +kernel
theorem part_konff : scan (.fork initial deck) 13 f_konff 5 56450 115355 = true := by decide +kernel
theorem part_konfk : scan (.fork initial deck) 13 f_konfk 5 106450 115360 = true := by decide +kernel
theorem part_konf : scan (.fork initial deck) 14 f_konf 4 6450 11535 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konfb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konff
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_konh : scan (.fork initial deck) 14 f_konh 4 8450 11537 = true := by decide +kernel
theorem part_konj : scan (.fork initial deck) 14 f_konj 4 10450 11539 = true := by decide +kernel
theorem part_kon : scan (.fork initial deck) 15 f_kon 3 1450 1153 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kond
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_konj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kook : scan (.fork initial deck) 14 f_kook 4 11550 11550 = true := by decide +kernel
theorem part_koom : scan (.fork initial deck) 14 f_koom 4 13550 11552 = true := by decide +kernel
theorem part_kooo : scan (.fork initial deck) 14 f_kooo 4 15550 11554 = true := by decide +kernel
theorem part_koo : scan (.fork initial deck) 15 f_koo 3 1550 1154 = true := by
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
    · exact part_kook
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kooo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kop : scan (.fork initial deck) 15 f_kop 3 1650 1155 = true := by decide +kernel
theorem part_koqg : scan (.fork initial deck) 14 f_koqg 4 7750 11566 = true := by decide +kernel
theorem part_koql : scan (.fork initial deck) 14 f_koql 4 12750 11571 = true := by decide +kernel
theorem part_koqm : scan (.fork initial deck) 14 f_koqm 4 13750 11572 = true := by decide +kernel
theorem part_koqo : scan (.fork initial deck) 14 f_koqo 4 15750 11574 = true := by decide +kernel
theorem part_koqp : scan (.fork initial deck) 14 f_koqp 4 16750 11575 = true := by decide +kernel
theorem part_koqq : scan (.fork initial deck) 14 f_koqq 4 17750 11576 = true := by decide +kernel
theorem part_koqs : scan (.fork initial deck) 14 f_koqs 4 19750 11578 = true := by decide +kernel
theorem part_koq : scan (.fork initial deck) 15 f_koq 3 1750 1156 = true := by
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
    · exact part_koqg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koql
  · apply takeCell
    · decide +kernel
    · exact part_koqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koqo
  · apply takeCell
    · decide +kernel
    · exact part_koqp
  · apply takeCell
    · decide +kernel
    · exact part_koqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koqs

theorem part_kora : scan (.fork initial deck) 14 f_kora 4 1850 11570 = true := by decide +kernel
theorem part_korb : scan (.fork initial deck) 14 f_korb 4 2850 11571 = true := by decide +kernel
theorem part_korc : scan (.fork initial deck) 14 f_korc 4 3850 11572 = true := by decide +kernel
theorem part_kord : scan (.fork initial deck) 14 f_kord 4 4850 11573 = true := by decide +kernel
theorem part_korf : scan (.fork initial deck) 14 f_korf 4 6850 11575 = true := by decide +kernel
theorem part_korg : scan (.fork initial deck) 14 f_korg 4 7850 11576 = true := by decide +kernel
theorem part_korh : scan (.fork initial deck) 14 f_korh 4 8850 11577 = true := by decide +kernel
theorem part_kork : scan (.fork initial deck) 14 f_kork 4 11850 11580 = true := by decide +kernel
theorem part_korla : scan (.fork initial deck) 13 f_korla 5 12850 115810 = true := by decide +kernel
theorem part_korld : scan (.fork initial deck) 13 f_korld 5 42850 115813 = true := by decide +kernel
theorem part_korli : scan (.fork initial deck) 13 f_korli 5 92850 115818 = true := by decide +kernel
theorem part_korlm : scan (.fork initial deck) 13 f_korlm 5 132850 115822 = true := by decide +kernel
theorem part_korlq : scan (.fork initial deck) 13 f_korlq 5 172850 115826 = true := by decide +kernel
theorem part_korl : scan (.fork initial deck) 14 f_korl 4 12850 11581 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_korla
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_korld
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_korli
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_korlm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_korlq
  · decide +kernel
  · decide +kernel

theorem part_kor : scan (.fork initial deck) 15 f_kor 3 1850 1157 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kora
  · apply takeCell
    · decide +kernel
    · exact part_korb
  · apply takeCell
    · decide +kernel
    · exact part_korc
  · apply takeCell
    · decide +kernel
    · exact part_kord
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_korf
  · apply takeCell
    · decide +kernel
    · exact part_korg
  · apply takeCell
    · decide +kernel
    · exact part_korh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kork
  · apply takeCell
    · decide +kernel
    · exact part_korl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kosg : scan (.fork initial deck) 14 f_kosg 4 7950 11586 = true := by decide +kernel
theorem part_kosn : scan (.fork initial deck) 14 f_kosn 4 14950 11593 = true := by decide +kernel
theorem part_koso : scan (.fork initial deck) 14 f_koso 4 15950 11594 = true := by decide +kernel
theorem part_kosq : scan (.fork initial deck) 14 f_kosq 4 17950 11596 = true := by decide +kernel
theorem part_koss : scan (.fork initial deck) 14 f_koss 4 19950 11598 = true := by decide +kernel
theorem part_kos : scan (.fork initial deck) 15 f_kos 3 1950 1158 = true := by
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
    · exact part_kosg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kosn
  · apply takeCell
    · decide +kernel
    · exact part_koso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kosq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_koss

theorem part_ko : scan (.fork initial deck) 16 f_ko 2 150 114 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_koa
  · apply takeCell
    · decide +kernel
    · exact part_kob
  · apply takeCell
    · decide +kernel
    · exact part_koc
  · apply takeCell
    · decide +kernel
    · exact part_kod
  · apply takeCell
    · decide +kernel
    · exact part_koe
  · apply takeCell
    · decide +kernel
    · exact part_kof
  · apply takeCell
    · decide +kernel
    · exact part_kog
  · apply takeCell
    · decide +kernel
    · exact part_koh
  · apply takeCell
    · decide +kernel
    · exact part_koi
  · apply takeCell
    · decide +kernel
    · exact part_koj
  · apply takeCell
    · decide +kernel
    · exact part_kok
  · apply takeCell
    · decide +kernel
    · exact part_kol
  · apply takeCell
    · decide +kernel
    · exact part_kom
  · apply takeCell
    · decide +kernel
    · exact part_kon
  · apply takeCell
    · decide +kernel
    · exact part_koo
  · apply takeCell
    · decide +kernel
    · exact part_kop
  · apply takeCell
    · decide +kernel
    · exact part_koq
  · apply takeCell
    · decide +kernel
    · exact part_kor
  · apply takeCell
    · decide +kernel
    · exact part_kos

theorem part_kpa : scan (.fork initial deck) 15 f_kpa 3 160 1150 = true := by decide +kernel
theorem part_kpba : scan (.fork initial deck) 14 f_kpba 4 260 11510 = true := by decide +kernel
theorem part_kpbb : scan (.fork initial deck) 14 f_kpbb 4 1260 11511 = true := by decide +kernel
theorem part_kpbd : scan (.fork initial deck) 14 f_kpbd 4 3260 11513 = true := by decide +kernel
theorem part_kpbe : scan (.fork initial deck) 14 f_kpbe 4 4260 11514 = true := by decide +kernel
theorem part_kpbg : scan (.fork initial deck) 14 f_kpbg 4 6260 11516 = true := by decide +kernel
theorem part_kpbh : scan (.fork initial deck) 14 f_kpbh 4 7260 11517 = true := by decide +kernel
theorem part_kpbi : scan (.fork initial deck) 14 f_kpbi 4 8260 11518 = true := by decide +kernel
theorem part_kpbk : scan (.fork initial deck) 14 f_kpbk 4 10260 11520 = true := by decide +kernel
theorem part_kpbl : scan (.fork initial deck) 14 f_kpbl 4 11260 11521 = true := by decide +kernel
theorem part_kpbm : scan (.fork initial deck) 14 f_kpbm 4 12260 11522 = true := by decide +kernel
theorem part_kpbo : scan (.fork initial deck) 14 f_kpbo 4 14260 11524 = true := by decide +kernel
theorem part_kpbq : scan (.fork initial deck) 14 f_kpbq 4 16260 11526 = true := by decide +kernel
theorem part_kpb : scan (.fork initial deck) 15 f_kpb 3 260 1151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kpba
  · apply takeCell
    · decide +kernel
    · exact part_kpbb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpbd
  · apply takeCell
    · decide +kernel
    · exact part_kpbe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpbg
  · apply takeCell
    · decide +kernel
    · exact part_kpbh
  · apply takeCell
    · decide +kernel
    · exact part_kpbi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpbk
  · apply takeCell
    · decide +kernel
    · exact part_kpbl
  · apply takeCell
    · decide +kernel
    · exact part_kpbm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpbo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpbq
  · decide +kernel
  · decide +kernel

theorem part_kpja : scan (.fork initial deck) 14 f_kpja 4 1060 11590 = true := by decide +kernel
theorem part_kpjb : scan (.fork initial deck) 14 f_kpjb 4 2060 11591 = true := by decide +kernel
theorem part_kpjc : scan (.fork initial deck) 14 f_kpjc 4 3060 11592 = true := by decide +kernel
theorem part_kpjd : scan (.fork initial deck) 14 f_kpjd 4 4060 11593 = true := by decide +kernel
theorem part_kpjf : scan (.fork initial deck) 14 f_kpjf 4 6060 11595 = true := by decide +kernel
theorem part_kpjg : scan (.fork initial deck) 14 f_kpjg 4 7060 11596 = true := by decide +kernel
theorem part_kpji : scan (.fork initial deck) 14 f_kpji 4 9060 11598 = true := by decide +kernel
theorem part_kpjj : scan (.fork initial deck) 14 f_kpjj 4 10060 11599 = true := by decide +kernel
theorem part_kpjk : scan (.fork initial deck) 14 f_kpjk 4 11060 11600 = true := by decide +kernel
theorem part_kpjla : scan (.fork initial deck) 13 f_kpjla 5 12060 116010 = true := by decide +kernel
theorem part_kpjld : scan (.fork initial deck) 13 f_kpjld 5 42060 116013 = true := by decide +kernel
theorem part_kpjle : scan (.fork initial deck) 13 f_kpjle 5 52060 116014 = true := by decide +kernel
theorem part_kpjlf : scan (.fork initial deck) 13 f_kpjlf 5 62060 116015 = true := by decide +kernel
theorem part_kpjlg : scan (.fork initial deck) 13 f_kpjlg 5 72060 116016 = true := by decide +kernel
theorem part_kpjlm : scan (.fork initial deck) 13 f_kpjlm 5 132060 116022 = true := by decide +kernel
theorem part_kpjl : scan (.fork initial deck) 14 f_kpjl 4 12060 11601 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kpjla
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpjld
  · apply takeCell
    · decide +kernel
    · exact part_kpjle
  · apply takeCell
    · decide +kernel
    · exact part_kpjlf
  · apply takeCell
    · decide +kernel
    · exact part_kpjlg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpjlm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kpjn : scan (.fork initial deck) 14 f_kpjn 4 14060 11603 = true := by decide +kernel
theorem part_kpjo : scan (.fork initial deck) 14 f_kpjo 4 15060 11604 = true := by decide +kernel
theorem part_kpj : scan (.fork initial deck) 15 f_kpj 3 1060 1159 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kpja
  · apply takeCell
    · decide +kernel
    · exact part_kpjb
  · apply takeCell
    · decide +kernel
    · exact part_kpjc
  · apply takeCell
    · decide +kernel
    · exact part_kpjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpjf
  · apply takeCell
    · decide +kernel
    · exact part_kpjg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpji
  · apply takeCell
    · decide +kernel
    · exact part_kpjj
  · apply takeCell
    · decide +kernel
    · exact part_kpjk
  · apply takeCell
    · decide +kernel
    · exact part_kpjl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpjn
  · apply takeCell
    · decide +kernel
    · exact part_kpjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kp : scan (.fork initial deck) 16 f_kp 2 160 115 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kpa
  · apply takeCell
    · decide +kernel
    · exact part_kpb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kqa : scan (.fork initial deck) 15 f_kqa 3 170 1160 = true := by decide +kernel
theorem part_kqc : scan (.fork initial deck) 15 f_kqc 3 370 1162 = true := by decide +kernel
theorem part_kqe : scan (.fork initial deck) 15 f_kqe 3 570 1164 = true := by decide +kernel
theorem part_kqgc : scan (.fork initial deck) 14 f_kqgc 4 2770 11662 = true := by decide +kernel
theorem part_kqge : scan (.fork initial deck) 14 f_kqge 4 4770 11664 = true := by decide +kernel
theorem part_kqgg : scan (.fork initial deck) 14 f_kqgg 4 6770 11666 = true := by decide +kernel
theorem part_kqgh : scan (.fork initial deck) 14 f_kqgh 4 7770 11667 = true := by decide +kernel
theorem part_kqgi : scan (.fork initial deck) 14 f_kqgi 4 8770 11668 = true := by decide +kernel
theorem part_kqgj : scan (.fork initial deck) 14 f_kqgj 4 9770 11669 = true := by decide +kernel
theorem part_kqgk : scan (.fork initial deck) 14 f_kqgk 4 10770 11670 = true := by decide +kernel
theorem part_kqgl : scan (.fork initial deck) 14 f_kqgl 4 11770 11671 = true := by decide +kernel
theorem part_kqgm : scan (.fork initial deck) 14 f_kqgm 4 12770 11672 = true := by decide +kernel
theorem part_kqgs : scan (.fork initial deck) 14 f_kqgs 4 18770 11678 = true := by decide +kernel
theorem part_kqg : scan (.fork initial deck) 15 f_kqg 3 770 1166 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqgg
  · apply takeCell
    · decide +kernel
    · exact part_kqgh
  · apply takeCell
    · decide +kernel
    · exact part_kqgi
  · apply takeCell
    · decide +kernel
    · exact part_kqgj
  · apply takeCell
    · decide +kernel
    · exact part_kqgk
  · apply takeCell
    · decide +kernel
    · exact part_kqgl
  · apply takeCell
    · decide +kernel
    · exact part_kqgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqgs

theorem part_kqi : scan (.fork initial deck) 15 f_kqi 3 970 1168 = true := by decide +kernel
theorem part_kqka : scan (.fork initial deck) 14 f_kqka 4 1170 11700 = true := by decide +kernel
theorem part_kqkc : scan (.fork initial deck) 14 f_kqkc 4 3170 11702 = true := by decide +kernel
theorem part_kqkg : scan (.fork initial deck) 14 f_kqkg 4 7170 11706 = true := by decide +kernel
theorem part_kqkk : scan (.fork initial deck) 14 f_kqkk 4 11170 11710 = true := by decide +kernel
theorem part_kqkq : scan (.fork initial deck) 14 f_kqkq 4 17170 11716 = true := by decide +kernel
theorem part_kqk : scan (.fork initial deck) 15 f_kqk 3 1170 1170 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kqka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqkq
  · decide +kernel
  · decide +kernel

theorem part_kql : scan (.fork initial deck) 15 f_kql 3 1270 1171 = true := by decide +kernel
theorem part_kqm : scan (.fork initial deck) 15 f_kqm 3 1370 1172 = true := by decide +kernel
theorem part_kqn : scan (.fork initial deck) 15 f_kqn 3 1470 1173 = true := by decide +kernel
theorem part_kqoi : scan (.fork initial deck) 14 f_kqoi 4 9570 11748 = true := by decide +kernel
theorem part_kqoo : scan (.fork initial deck) 14 f_kqoo 4 15570 11754 = true := by decide +kernel
theorem part_kqop : scan (.fork initial deck) 14 f_kqop 4 16570 11755 = true := by decide +kernel
theorem part_kqoq : scan (.fork initial deck) 14 f_kqoq 4 17570 11756 = true := by decide +kernel
theorem part_kqo : scan (.fork initial deck) 15 f_kqo 3 1570 1174 = true := by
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
    · exact part_kqoi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqoo
  · apply takeCell
    · decide +kernel
    · exact part_kqop
  · apply takeCell
    · decide +kernel
    · exact part_kqoq
  · decide +kernel
  · decide +kernel

theorem part_kqp : scan (.fork initial deck) 15 f_kqp 3 1670 1175 = true := by decide +kernel
theorem part_kqq : scan (.fork initial deck) 15 f_kqq 3 1770 1176 = true := by decide +kernel
theorem part_kqr : scan (.fork initial deck) 15 f_kqr 3 1870 1177 = true := by decide +kernel
theorem part_kq : scan (.fork initial deck) 16 f_kq 2 170 116 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kqk
  · apply takeCell
    · decide +kernel
    · exact part_kql
  · apply takeCell
    · decide +kernel
    · exact part_kqm
  · apply takeCell
    · decide +kernel
    · exact part_kqn
  · apply takeCell
    · decide +kernel
    · exact part_kqo
  · apply takeCell
    · decide +kernel
    · exact part_kqp
  · apply takeCell
    · decide +kernel
    · exact part_kqq
  · apply takeCell
    · decide +kernel
    · exact part_kqr
  · decide +kernel

theorem part_kra : scan (.fork initial deck) 15 f_kra 3 180 1170 = true := by decide +kernel
theorem part_krd : scan (.fork initial deck) 15 f_krd 3 480 1173 = true := by decide +kernel
theorem part_krf : scan (.fork initial deck) 15 f_krf 3 680 1175 = true := by decide +kernel
theorem part_krg : scan (.fork initial deck) 15 f_krg 3 780 1176 = true := by decide +kernel
theorem part_krj : scan (.fork initial deck) 15 f_krj 3 1080 1179 = true := by decide +kernel
theorem part_kr : scan (.fork initial deck) 16 f_kr 2 180 117 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kra
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_krd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_krf
  · apply takeCell
    · decide +kernel
    · exact part_krg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_krj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ksa : scan (.fork initial deck) 15 f_ksa 3 190 1180 = true := by decide +kernel
theorem part_ksc : scan (.fork initial deck) 15 f_ksc 3 390 1182 = true := by decide +kernel
theorem part_kse : scan (.fork initial deck) 15 f_kse 3 590 1184 = true := by decide +kernel
theorem part_ksf : scan (.fork initial deck) 15 f_ksf 3 690 1185 = true := by decide +kernel
theorem part_ksgc : scan (.fork initial deck) 14 f_ksgc 4 2790 11862 = true := by decide +kernel
theorem part_ksge : scan (.fork initial deck) 14 f_ksge 4 4790 11864 = true := by decide +kernel
theorem part_ksgi : scan (.fork initial deck) 14 f_ksgi 4 8790 11868 = true := by decide +kernel
theorem part_ksgk : scan (.fork initial deck) 14 f_ksgk 4 10790 11870 = true := by decide +kernel
theorem part_ksgl : scan (.fork initial deck) 14 f_ksgl 4 11790 11871 = true := by decide +kernel
theorem part_ksgm : scan (.fork initial deck) 14 f_ksgm 4 12790 11872 = true := by decide +kernel
theorem part_ksgs : scan (.fork initial deck) 14 f_ksgs 4 18790 11878 = true := by decide +kernel
theorem part_ksg : scan (.fork initial deck) 15 f_ksg 3 790 1186 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksge
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksgk
  · apply takeCell
    · decide +kernel
    · exact part_ksgl
  · apply takeCell
    · decide +kernel
    · exact part_ksgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksgs

theorem part_ksha : scan (.fork initial deck) 14 f_ksha 4 890 11870 = true := by decide +kernel
theorem part_kshb : scan (.fork initial deck) 14 f_kshb 4 1890 11871 = true := by decide +kernel
theorem part_kshc : scan (.fork initial deck) 14 f_kshc 4 2890 11872 = true := by decide +kernel
theorem part_kshl : scan (.fork initial deck) 14 f_kshl 4 11890 11881 = true := by decide +kernel
theorem part_ksh : scan (.fork initial deck) 15 f_ksh 3 890 1187 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ksha
  · apply takeCell
    · decide +kernel
    · exact part_kshb
  · apply takeCell
    · decide +kernel
    · exact part_kshc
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
    · exact part_kshl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ksia : scan (.fork initial deck) 14 f_ksia 4 990 11880 = true := by decide +kernel
theorem part_ksic : scan (.fork initial deck) 14 f_ksic 4 2990 11882 = true := by decide +kernel
theorem part_ksie : scan (.fork initial deck) 14 f_ksie 4 4990 11884 = true := by decide +kernel
theorem part_ksio : scan (.fork initial deck) 14 f_ksio 4 14990 11894 = true := by decide +kernel
theorem part_ksiq : scan (.fork initial deck) 14 f_ksiq 4 16990 11896 = true := by decide +kernel
theorem part_ksi : scan (.fork initial deck) 15 f_ksi 3 990 1188 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ksia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksie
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
    · exact part_ksio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksiq
  · decide +kernel
  · decide +kernel

theorem part_ksj : scan (.fork initial deck) 15 f_ksj 3 1090 1189 = true := by decide +kernel
theorem part_kska : scan (.fork initial deck) 14 f_kska 4 1190 11900 = true := by decide +kernel
theorem part_kskc : scan (.fork initial deck) 14 f_kskc 4 3190 11902 = true := by decide +kernel
theorem part_kskd : scan (.fork initial deck) 14 f_kskd 4 4190 11903 = true := by decide +kernel
theorem part_kske : scan (.fork initial deck) 14 f_kske 4 5190 11904 = true := by decide +kernel
theorem part_kski : scan (.fork initial deck) 14 f_kski 4 9190 11908 = true := by decide +kernel
theorem part_kskk : scan (.fork initial deck) 14 f_kskk 4 11190 11910 = true := by decide +kernel
theorem part_kskl : scan (.fork initial deck) 14 f_kskl 4 12190 11911 = true := by decide +kernel
theorem part_kskm : scan (.fork initial deck) 14 f_kskm 4 13190 11912 = true := by decide +kernel
theorem part_kskn : scan (.fork initial deck) 14 f_kskn 4 14190 11913 = true := by decide +kernel
theorem part_ksks : scan (.fork initial deck) 14 f_ksks 4 19190 11918 = true := by decide +kernel
theorem part_ksk : scan (.fork initial deck) 15 f_ksk 3 1190 1190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kska
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kskc
  · apply takeCell
    · decide +kernel
    · exact part_kskd
  · apply takeCell
    · decide +kernel
    · exact part_kske
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kski
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kskk
  · apply takeCell
    · decide +kernel
    · exact part_kskl
  · apply takeCell
    · decide +kernel
    · exact part_kskm
  · apply takeCell
    · decide +kernel
    · exact part_kskn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksks

theorem part_ksla : scan (.fork initial deck) 14 f_ksla 4 1290 11910 = true := by decide +kernel
theorem part_kslb : scan (.fork initial deck) 14 f_kslb 4 2290 11911 = true := by decide +kernel
theorem part_kslc : scan (.fork initial deck) 14 f_kslc 4 3290 11912 = true := by decide +kernel
theorem part_ksli : scan (.fork initial deck) 14 f_ksli 4 9290 11918 = true := by decide +kernel
theorem part_kslj : scan (.fork initial deck) 14 f_kslj 4 10290 11919 = true := by decide +kernel
theorem part_kslq : scan (.fork initial deck) 14 f_kslq 4 17290 11926 = true := by decide +kernel
theorem part_ksl : scan (.fork initial deck) 15 f_ksl 3 1290 1191 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ksla
  · apply takeCell
    · decide +kernel
    · exact part_kslb
  · apply takeCell
    · decide +kernel
    · exact part_kslc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksli
  · apply takeCell
    · decide +kernel
    · exact part_kslj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kslq
  · decide +kernel
  · decide +kernel

theorem part_ksm : scan (.fork initial deck) 15 f_ksm 3 1390 1192 = true := by decide +kernel
theorem part_ksn : scan (.fork initial deck) 15 f_ksn 3 1490 1193 = true := by decide +kernel
theorem part_kso : scan (.fork initial deck) 15 f_kso 3 1590 1194 = true := by decide +kernel
theorem part_ksp : scan (.fork initial deck) 15 f_ksp 3 1690 1195 = true := by decide +kernel
theorem part_ksq : scan (.fork initial deck) 15 f_ksq 3 1790 1196 = true := by decide +kernel
theorem part_ksr : scan (.fork initial deck) 15 f_ksr 3 1890 1197 = true := by decide +kernel
theorem part_kssa : scan (.fork initial deck) 14 f_kssa 4 1990 11980 = true := by decide +kernel
theorem part_kssc : scan (.fork initial deck) 14 f_kssc 4 3990 11982 = true := by decide +kernel
theorem part_kssg : scan (.fork initial deck) 14 f_kssg 4 7990 11986 = true := by decide +kernel
theorem part_kssh : scan (.fork initial deck) 14 f_kssh 4 8990 11987 = true := by decide +kernel
theorem part_kssi : scan (.fork initial deck) 14 f_kssi 4 9990 11988 = true := by decide +kernel
theorem part_ksska : scan (.fork initial deck) 13 f_ksska 5 11990 119900 = true := by decide +kernel
theorem part_ksskc : scan (.fork initial deck) 13 f_ksskc 5 31990 119902 = true := by decide +kernel
theorem part_ksskq : scan (.fork initial deck) 13 f_ksskq 5 171990 119916 = true := by decide +kernel
theorem part_kssks : scan (.fork initial deck) 13 f_kssks 5 191990 119918 = true := by decide +kernel
theorem part_kssk : scan (.fork initial deck) 14 f_kssk 4 11990 11990 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ksska
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksskc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_ksskq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kssks

theorem part_kssla : scan (.fork initial deck) 13 f_kssla 5 12990 119910 = true := by decide +kernel
theorem part_ksslg : scan (.fork initial deck) 13 f_ksslg 5 72990 119916 = true := by decide +kernel
theorem part_ksslj : scan (.fork initial deck) 13 f_ksslj 5 102990 119919 = true := by decide +kernel
theorem part_ksslo : scan (.fork initial deck) 13 f_ksslo 5 152990 119924 = true := by decide +kernel
theorem part_kssl : scan (.fork initial deck) 14 f_kssl 4 12990 11991 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kssla
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksslg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksslj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksslo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_kssm : scan (.fork initial deck) 14 f_kssm 4 13990 11992 = true := by decide +kernel
theorem part_ksso : scan (.fork initial deck) 14 f_ksso 4 15990 11994 = true := by decide +kernel
theorem part_kssq : scan (.fork initial deck) 14 f_kssq 4 17990 11996 = true := by decide +kernel
theorem part_kssr : scan (.fork initial deck) 14 f_kssr 4 18990 11997 = true := by decide +kernel
theorem part_ksss : scan (.fork initial deck) 14 f_ksss 4 19990 11998 = true := by decide +kernel
theorem part_kss : scan (.fork initial deck) 15 f_kss 3 1990 1198 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_kssa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kssc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kssg
  · apply takeCell
    · decide +kernel
    · exact part_kssh
  · apply takeCell
    · decide +kernel
    · exact part_kssi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kssk
  · apply takeCell
    · decide +kernel
    · exact part_kssl
  · apply takeCell
    · decide +kernel
    · exact part_kssm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kssq
  · apply takeCell
    · decide +kernel
    · exact part_kssr
  · apply takeCell
    · decide +kernel
    · exact part_ksss

theorem part_ks : scan (.fork initial deck) 16 f_ks 2 190 118 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ksa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ksc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_kse
  · apply takeCell
    · decide +kernel
    · exact part_ksf
  · apply takeCell
    · decide +kernel
    · exact part_ksg
  · apply takeCell
    · decide +kernel
    · exact part_ksh
  · apply takeCell
    · decide +kernel
    · exact part_ksi
  · apply takeCell
    · decide +kernel
    · exact part_ksj
  · apply takeCell
    · decide +kernel
    · exact part_ksk
  · apply takeCell
    · decide +kernel
    · exact part_ksl
  · apply takeCell
    · decide +kernel
    · exact part_ksm
  · apply takeCell
    · decide +kernel
    · exact part_ksn
  · apply takeCell
    · decide +kernel
    · exact part_kso
  · apply takeCell
    · decide +kernel
    · exact part_ksp
  · apply takeCell
    · decide +kernel
    · exact part_ksq
  · apply takeCell
    · decide +kernel
    · exact part_ksr
  · apply takeCell
    · decide +kernel
    · exact part_kss

theorem part_k : scan (.fork initial deck) 17 f_k 1 10 10 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ka
  · apply takeCell
    · decide +kernel
    · exact part_kb
  · apply takeCell
    · decide +kernel
    · exact part_kc
  · apply takeCell
    · decide +kernel
    · exact part_kd
  · apply takeCell
    · decide +kernel
    · exact part_ke
  · apply takeCell
    · decide +kernel
    · exact part_kf
  · apply takeCell
    · decide +kernel
    · exact part_kg
  · apply takeCell
    · decide +kernel
    · exact part_kh
  · apply takeCell
    · decide +kernel
    · exact part_ki
  · apply takeCell
    · decide +kernel
    · exact part_kj
  · apply takeCell
    · decide +kernel
    · exact part_kk
  · apply takeCell
    · decide +kernel
    · exact part_kl
  · apply takeCell
    · decide +kernel
    · exact part_km
  · apply takeCell
    · decide +kernel
    · exact part_kn
  · apply takeCell
    · decide +kernel
    · exact part_ko
  · apply takeCell
    · decide +kernel
    · exact part_kp
  · apply takeCell
    · decide +kernel
    · exact part_kq
  · apply takeCell
    · decide +kernel
    · exact part_kr
  · apply takeCell
    · decide +kernel
    · exact part_ks

end FourPhase.Prefix.Exacts
