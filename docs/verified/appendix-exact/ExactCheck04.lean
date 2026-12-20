import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_eaaa : scan (.fork initial deck) 14 f_eaaa 4 4 4000 = true := by decide +kernel
theorem part_eaab : scan (.fork initial deck) 14 f_eaab 4 1004 4001 = true := by decide +kernel
theorem part_eaae : scan (.fork initial deck) 14 f_eaae 4 4004 4004 = true := by decide +kernel
theorem part_eaaf : scan (.fork initial deck) 14 f_eaaf 4 5004 4005 = true := by decide +kernel
theorem part_eaai : scan (.fork initial deck) 14 f_eaai 4 8004 4008 = true := by decide +kernel
theorem part_eaam : scan (.fork initial deck) 14 f_eaam 4 12004 4012 = true := by decide +kernel
theorem part_eaa : scan (.fork initial deck) 15 f_eaa 3 4 400 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eaaa
  · apply takeCell
    · decide +kernel
    · exact part_eaab
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaae
  · apply takeCell
    · decide +kernel
    · exact part_eaaf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaai
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eab : scan (.fork initial deck) 15 f_eab 3 104 401 = true := by decide +kernel
theorem part_eac : scan (.fork initial deck) 15 f_eac 3 204 402 = true := by decide +kernel
theorem part_ead : scan (.fork initial deck) 15 f_ead 3 304 403 = true := by decide +kernel
theorem part_eae : scan (.fork initial deck) 15 f_eae 3 404 404 = true := by decide +kernel
theorem part_eaf : scan (.fork initial deck) 15 f_eaf 3 504 405 = true := by decide +kernel
theorem part_eag : scan (.fork initial deck) 15 f_eag 3 604 406 = true := by decide +kernel
theorem part_eaia : scan (.fork initial deck) 14 f_eaia 4 804 4080 = true := by decide +kernel
theorem part_eaic : scan (.fork initial deck) 14 f_eaic 4 2804 4082 = true := by decide +kernel
theorem part_eaie : scan (.fork initial deck) 14 f_eaie 4 4804 4084 = true := by decide +kernel
theorem part_eaii : scan (.fork initial deck) 14 f_eaii 4 8804 4088 = true := by decide +kernel
theorem part_eaim : scan (.fork initial deck) 14 f_eaim 4 12804 4092 = true := by decide +kernel
theorem part_eai : scan (.fork initial deck) 15 f_eai 3 804 408 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eaia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eaj : scan (.fork initial deck) 15 f_eaj 3 904 409 = true := by decide +kernel
theorem part_eak : scan (.fork initial deck) 15 f_eak 3 1004 410 = true := by decide +kernel
theorem part_eama : scan (.fork initial deck) 14 f_eama 4 1204 4120 = true := by decide +kernel
theorem part_eamk : scan (.fork initial deck) 14 f_eamk 4 11204 4130 = true := by decide +kernel
theorem part_eamm : scan (.fork initial deck) 14 f_eamm 4 13204 4132 = true := by decide +kernel
theorem part_eamn : scan (.fork initial deck) 14 f_eamn 4 14204 4133 = true := by decide +kernel
theorem part_eam : scan (.fork initial deck) 15 f_eam 3 1204 412 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eama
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
    · exact part_eamk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eamm
  · apply takeCell
    · decide +kernel
    · exact part_eamn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ean : scan (.fork initial deck) 15 f_ean 3 1304 413 = true := by decide +kernel
theorem part_eaq : scan (.fork initial deck) 15 f_eaq 3 1604 416 = true := by decide +kernel
theorem part_ea : scan (.fork initial deck) 16 f_ea 2 4 40 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eaa
  · apply takeCell
    · decide +kernel
    · exact part_eab
  · apply takeCell
    · decide +kernel
    · exact part_eac
  · apply takeCell
    · decide +kernel
    · exact part_ead
  · apply takeCell
    · decide +kernel
    · exact part_eae
  · apply takeCell
    · decide +kernel
    · exact part_eaf
  · apply takeCell
    · decide +kernel
    · exact part_eag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eai
  · apply takeCell
    · decide +kernel
    · exact part_eaj
  · apply takeCell
    · decide +kernel
    · exact part_eak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eam
  · apply takeCell
    · decide +kernel
    · exact part_ean
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eaq
  · decide +kernel
  · decide +kernel

theorem part_eba : scan (.fork initial deck) 15 f_eba 3 14 410 = true := by decide +kernel
theorem part_ebb : scan (.fork initial deck) 15 f_ebb 3 114 411 = true := by decide +kernel
theorem part_ebc : scan (.fork initial deck) 15 f_ebc 3 214 412 = true := by decide +kernel
theorem part_ebd : scan (.fork initial deck) 15 f_ebd 3 314 413 = true := by decide +kernel
theorem part_ebe : scan (.fork initial deck) 15 f_ebe 3 414 414 = true := by decide +kernel
theorem part_ebj : scan (.fork initial deck) 15 f_ebj 3 914 419 = true := by decide +kernel
theorem part_ebn : scan (.fork initial deck) 15 f_ebn 3 1314 423 = true := by decide +kernel
theorem part_eb : scan (.fork initial deck) 16 f_eb 2 14 41 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eba
  · apply takeCell
    · decide +kernel
    · exact part_ebb
  · apply takeCell
    · decide +kernel
    · exact part_ebc
  · apply takeCell
    · decide +kernel
    · exact part_ebd
  · apply takeCell
    · decide +kernel
    · exact part_ebe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ebj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ebn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eca : scan (.fork initial deck) 15 f_eca 3 24 420 = true := by decide +kernel
theorem part_ecb : scan (.fork initial deck) 15 f_ecb 3 124 421 = true := by decide +kernel
theorem part_ecca : scan (.fork initial deck) 14 f_ecca 4 224 4220 = true := by decide +kernel
theorem part_eccb : scan (.fork initial deck) 14 f_eccb 4 1224 4221 = true := by decide +kernel
theorem part_eccc : scan (.fork initial deck) 14 f_eccc 4 2224 4222 = true := by decide +kernel
theorem part_eccd : scan (.fork initial deck) 14 f_eccd 4 3224 4223 = true := by decide +kernel
theorem part_ecce : scan (.fork initial deck) 14 f_ecce 4 4224 4224 = true := by decide +kernel
theorem part_ecc : scan (.fork initial deck) 15 f_ecc 3 224 422 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ecca
  · apply takeCell
    · decide +kernel
    · exact part_eccb
  · apply takeCell
    · decide +kernel
    · exact part_eccc
  · apply takeCell
    · decide +kernel
    · exact part_eccd
  · apply takeCell
    · decide +kernel
    · exact part_ecce
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ecd : scan (.fork initial deck) 15 f_ecd 3 324 423 = true := by decide +kernel
theorem part_ecec : scan (.fork initial deck) 14 f_ecec 4 2424 4242 = true := by decide +kernel
theorem part_eced : scan (.fork initial deck) 14 f_eced 4 3424 4243 = true := by decide +kernel
theorem part_ecee : scan (.fork initial deck) 14 f_ecee 4 4424 4244 = true := by decide +kernel
theorem part_ecei : scan (.fork initial deck) 14 f_ecei 4 8424 4248 = true := by decide +kernel
theorem part_eceo : scan (.fork initial deck) 14 f_eceo 4 14424 4254 = true := by decide +kernel
theorem part_ece : scan (.fork initial deck) 15 f_ece 3 424 424 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecec
  · apply takeCell
    · decide +kernel
    · exact part_eced
  · apply takeCell
    · decide +kernel
    · exact part_ecee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eceo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ecf : scan (.fork initial deck) 15 f_ecf 3 524 425 = true := by decide +kernel
theorem part_ecg : scan (.fork initial deck) 15 f_ecg 3 624 426 = true := by decide +kernel
theorem part_eci : scan (.fork initial deck) 15 f_eci 3 824 428 = true := by decide +kernel
theorem part_eck : scan (.fork initial deck) 15 f_eck 3 1024 430 = true := by decide +kernel
theorem part_ecm : scan (.fork initial deck) 15 f_ecm 3 1224 432 = true := by decide +kernel
theorem part_ecn : scan (.fork initial deck) 15 f_ecn 3 1324 433 = true := by decide +kernel
theorem part_eco : scan (.fork initial deck) 15 f_eco 3 1424 434 = true := by decide +kernel
theorem part_ecr : scan (.fork initial deck) 15 f_ecr 3 1724 437 = true := by decide +kernel
theorem part_ecsa : scan (.fork initial deck) 14 f_ecsa 4 1824 4380 = true := by decide +kernel
theorem part_ecsb : scan (.fork initial deck) 14 f_ecsb 4 2824 4381 = true := by decide +kernel
theorem part_ecsc : scan (.fork initial deck) 14 f_ecsc 4 3824 4382 = true := by decide +kernel
theorem part_ecse : scan (.fork initial deck) 14 f_ecse 4 5824 4384 = true := by decide +kernel
theorem part_ecsi : scan (.fork initial deck) 14 f_ecsi 4 9824 4388 = true := by decide +kernel
theorem part_ecsk : scan (.fork initial deck) 14 f_ecsk 4 11824 4390 = true := by decide +kernel
theorem part_ecsm : scan (.fork initial deck) 14 f_ecsm 4 13824 4392 = true := by decide +kernel
theorem part_ecso : scan (.fork initial deck) 14 f_ecso 4 15824 4394 = true := by decide +kernel
theorem part_ecss : scan (.fork initial deck) 14 f_ecss 4 19824 4398 = true := by decide +kernel
theorem part_ecs : scan (.fork initial deck) 15 f_ecs 3 1824 438 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ecsa
  · apply takeCell
    · decide +kernel
    · exact part_ecsb
  · apply takeCell
    · decide +kernel
    · exact part_ecsc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecse
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecsi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecss

theorem part_ec : scan (.fork initial deck) 16 f_ec 2 24 42 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eca
  · apply takeCell
    · decide +kernel
    · exact part_ecb
  · apply takeCell
    · decide +kernel
    · exact part_ecc
  · apply takeCell
    · decide +kernel
    · exact part_ecd
  · apply takeCell
    · decide +kernel
    · exact part_ece
  · apply takeCell
    · decide +kernel
    · exact part_ecf
  · apply takeCell
    · decide +kernel
    · exact part_ecg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eci
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eck
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecm
  · apply takeCell
    · decide +kernel
    · exact part_ecn
  · apply takeCell
    · decide +kernel
    · exact part_eco
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ecr
  · apply takeCell
    · decide +kernel
    · exact part_ecs

theorem part_edab : scan (.fork initial deck) 14 f_edab 4 1034 4301 = true := by decide +kernel
theorem part_edaj : scan (.fork initial deck) 14 f_edaj 4 9034 4309 = true := by decide +kernel
theorem part_edak : scan (.fork initial deck) 14 f_edak 4 10034 4310 = true := by decide +kernel
theorem part_edal : scan (.fork initial deck) 14 f_edal 4 11034 4311 = true := by decide +kernel
theorem part_edam : scan (.fork initial deck) 14 f_edam 4 12034 4312 = true := by decide +kernel
theorem part_edao : scan (.fork initial deck) 14 f_edao 4 14034 4314 = true := by decide +kernel
theorem part_eda : scan (.fork initial deck) 15 f_eda 3 34 430 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edab
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edaj
  · apply takeCell
    · decide +kernel
    · exact part_edak
  · apply takeCell
    · decide +kernel
    · exact part_edal
  · apply takeCell
    · decide +kernel
    · exact part_edam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_edb : scan (.fork initial deck) 15 f_edb 3 134 431 = true := by decide +kernel
theorem part_edcb : scan (.fork initial deck) 14 f_edcb 4 1234 4321 = true := by decide +kernel
theorem part_edce : scan (.fork initial deck) 14 f_edce 4 4234 4324 = true := by decide +kernel
theorem part_edcf : scan (.fork initial deck) 14 f_edcf 4 5234 4325 = true := by decide +kernel
theorem part_edcg : scan (.fork initial deck) 14 f_edcg 4 6234 4326 = true := by decide +kernel
theorem part_edch : scan (.fork initial deck) 14 f_edch 4 7234 4327 = true := by decide +kernel
theorem part_edci : scan (.fork initial deck) 14 f_edci 4 8234 4328 = true := by decide +kernel
theorem part_edcj : scan (.fork initial deck) 14 f_edcj 4 9234 4329 = true := by decide +kernel
theorem part_edcn : scan (.fork initial deck) 14 f_edcn 4 13234 4333 = true := by decide +kernel
theorem part_edco : scan (.fork initial deck) 14 f_edco 4 14234 4334 = true := by decide +kernel
theorem part_edc : scan (.fork initial deck) 15 f_edc 3 234 432 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edcb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edce
  · apply takeCell
    · decide +kernel
    · exact part_edcf
  · apply takeCell
    · decide +kernel
    · exact part_edcg
  · apply takeCell
    · decide +kernel
    · exact part_edch
  · apply takeCell
    · decide +kernel
    · exact part_edci
  · apply takeCell
    · decide +kernel
    · exact part_edcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edcn
  · apply takeCell
    · decide +kernel
    · exact part_edco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_edd : scan (.fork initial deck) 15 f_edd 3 334 433 = true := by decide +kernel
theorem part_ede : scan (.fork initial deck) 15 f_ede 3 434 434 = true := by decide +kernel
theorem part_edf : scan (.fork initial deck) 15 f_edf 3 534 435 = true := by decide +kernel
theorem part_edgh : scan (.fork initial deck) 14 f_edgh 4 7634 4367 = true := by decide +kernel
theorem part_edgj : scan (.fork initial deck) 14 f_edgj 4 9634 4369 = true := by decide +kernel
theorem part_edgl : scan (.fork initial deck) 14 f_edgl 4 11634 4371 = true := by decide +kernel
theorem part_edgm : scan (.fork initial deck) 14 f_edgm 4 12634 4372 = true := by decide +kernel
theorem part_edgp : scan (.fork initial deck) 14 f_edgp 4 15634 4375 = true := by decide +kernel
theorem part_edgr : scan (.fork initial deck) 14 f_edgr 4 17634 4377 = true := by decide +kernel
theorem part_edg : scan (.fork initial deck) 15 f_edg 3 634 436 = true := by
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
    · exact part_edgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edgj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edgl
  · apply takeCell
    · decide +kernel
    · exact part_edgm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edgp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edgr
  · decide +kernel

theorem part_edh : scan (.fork initial deck) 15 f_edh 3 734 437 = true := by decide +kernel
theorem part_edi : scan (.fork initial deck) 15 f_edi 3 834 438 = true := by decide +kernel
theorem part_edja : scan (.fork initial deck) 14 f_edja 4 934 4390 = true := by decide +kernel
theorem part_edjb : scan (.fork initial deck) 14 f_edjb 4 1934 4391 = true := by decide +kernel
theorem part_edjc : scan (.fork initial deck) 14 f_edjc 4 2934 4392 = true := by decide +kernel
theorem part_edjd : scan (.fork initial deck) 14 f_edjd 4 3934 4393 = true := by decide +kernel
theorem part_edje : scan (.fork initial deck) 14 f_edje 4 4934 4394 = true := by decide +kernel
theorem part_edjf : scan (.fork initial deck) 14 f_edjf 4 5934 4395 = true := by decide +kernel
theorem part_edjg : scan (.fork initial deck) 14 f_edjg 4 6934 4396 = true := by decide +kernel
theorem part_edjh : scan (.fork initial deck) 14 f_edjh 4 7934 4397 = true := by decide +kernel
theorem part_edji : scan (.fork initial deck) 14 f_edji 4 8934 4398 = true := by decide +kernel
theorem part_edjl : scan (.fork initial deck) 14 f_edjl 4 11934 4401 = true := by decide +kernel
theorem part_edj : scan (.fork initial deck) 15 f_edj 3 934 439 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_edja
  · apply takeCell
    · decide +kernel
    · exact part_edjb
  · apply takeCell
    · decide +kernel
    · exact part_edjc
  · apply takeCell
    · decide +kernel
    · exact part_edjd
  · apply takeCell
    · decide +kernel
    · exact part_edje
  · apply takeCell
    · decide +kernel
    · exact part_edjf
  · apply takeCell
    · decide +kernel
    · exact part_edjg
  · apply takeCell
    · decide +kernel
    · exact part_edjh
  · apply takeCell
    · decide +kernel
    · exact part_edji
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_edjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_edk : scan (.fork initial deck) 15 f_edk 3 1034 440 = true := by decide +kernel
theorem part_edl : scan (.fork initial deck) 15 f_edl 3 1134 441 = true := by decide +kernel
theorem part_edm : scan (.fork initial deck) 15 f_edm 3 1234 442 = true := by decide +kernel
theorem part_edn : scan (.fork initial deck) 15 f_edn 3 1334 443 = true := by decide +kernel
theorem part_edo : scan (.fork initial deck) 15 f_edo 3 1434 444 = true := by decide +kernel
theorem part_edp : scan (.fork initial deck) 15 f_edp 3 1534 445 = true := by decide +kernel
theorem part_edq : scan (.fork initial deck) 15 f_edq 3 1634 446 = true := by decide +kernel
theorem part_edr : scan (.fork initial deck) 15 f_edr 3 1734 447 = true := by decide +kernel
theorem part_eds : scan (.fork initial deck) 15 f_eds 3 1834 448 = true := by decide +kernel
theorem part_ed : scan (.fork initial deck) 16 f_ed 2 34 43 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eda
  · apply takeCell
    · decide +kernel
    · exact part_edb
  · apply takeCell
    · decide +kernel
    · exact part_edc
  · apply takeCell
    · decide +kernel
    · exact part_edd
  · apply takeCell
    · decide +kernel
    · exact part_ede
  · apply takeCell
    · decide +kernel
    · exact part_edf
  · apply takeCell
    · decide +kernel
    · exact part_edg
  · apply takeCell
    · decide +kernel
    · exact part_edh
  · apply takeCell
    · decide +kernel
    · exact part_edi
  · apply takeCell
    · decide +kernel
    · exact part_edj
  · apply takeCell
    · decide +kernel
    · exact part_edk
  · apply takeCell
    · decide +kernel
    · exact part_edl
  · apply takeCell
    · decide +kernel
    · exact part_edm
  · apply takeCell
    · decide +kernel
    · exact part_edn
  · apply takeCell
    · decide +kernel
    · exact part_edo
  · apply takeCell
    · decide +kernel
    · exact part_edp
  · apply takeCell
    · decide +kernel
    · exact part_edq
  · apply takeCell
    · decide +kernel
    · exact part_edr
  · apply takeCell
    · decide +kernel
    · exact part_eds

theorem part_eeaa : scan (.fork initial deck) 14 f_eeaa 4 44 4400 = true := by decide +kernel
theorem part_eeab : scan (.fork initial deck) 14 f_eeab 4 1044 4401 = true := by decide +kernel
theorem part_eeac : scan (.fork initial deck) 14 f_eeac 4 2044 4402 = true := by decide +kernel
theorem part_eead : scan (.fork initial deck) 14 f_eead 4 3044 4403 = true := by decide +kernel
theorem part_eeaea : scan (.fork initial deck) 13 f_eeaea 5 4044 44040 = true := by decide +kernel
theorem part_eeaee : scan (.fork initial deck) 13 f_eeaee 5 44044 44044 = true := by decide +kernel
theorem part_eeaeg : scan (.fork initial deck) 13 f_eeaeg 5 64044 44046 = true := by decide +kernel
theorem part_eeaei : scan (.fork initial deck) 13 f_eeaei 5 84044 44048 = true := by decide +kernel
theorem part_eeae : scan (.fork initial deck) 14 f_eeae 4 4044 4404 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeaea
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeaee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeaeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeaei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eeaf : scan (.fork initial deck) 14 f_eeaf 4 5044 4405 = true := by decide +kernel
theorem part_eeag : scan (.fork initial deck) 14 f_eeag 4 6044 4406 = true := by decide +kernel
theorem part_eeah : scan (.fork initial deck) 14 f_eeah 4 7044 4407 = true := by decide +kernel
theorem part_eeai : scan (.fork initial deck) 14 f_eeai 4 8044 4408 = true := by decide +kernel
theorem part_eeaj : scan (.fork initial deck) 14 f_eeaj 4 9044 4409 = true := by decide +kernel
theorem part_eeak : scan (.fork initial deck) 14 f_eeak 4 10044 4410 = true := by decide +kernel
theorem part_eeam : scan (.fork initial deck) 14 f_eeam 4 12044 4412 = true := by decide +kernel
theorem part_eean : scan (.fork initial deck) 14 f_eean 4 13044 4413 = true := by decide +kernel
theorem part_eeao : scan (.fork initial deck) 14 f_eeao 4 14044 4414 = true := by decide +kernel
theorem part_eeaq : scan (.fork initial deck) 14 f_eeaq 4 16044 4416 = true := by decide +kernel
theorem part_eear : scan (.fork initial deck) 14 f_eear 4 17044 4417 = true := by decide +kernel
theorem part_eea : scan (.fork initial deck) 15 f_eea 3 44 440 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeaa
  · apply takeCell
    · decide +kernel
    · exact part_eeab
  · apply takeCell
    · decide +kernel
    · exact part_eeac
  · apply takeCell
    · decide +kernel
    · exact part_eead
  · apply takeCell
    · decide +kernel
    · exact part_eeae
  · apply takeCell
    · decide +kernel
    · exact part_eeaf
  · apply takeCell
    · decide +kernel
    · exact part_eeag
  · apply takeCell
    · decide +kernel
    · exact part_eeah
  · apply takeCell
    · decide +kernel
    · exact part_eeai
  · apply takeCell
    · decide +kernel
    · exact part_eeaj
  · apply takeCell
    · decide +kernel
    · exact part_eeak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeam
  · apply takeCell
    · decide +kernel
    · exact part_eean
  · apply takeCell
    · decide +kernel
    · exact part_eeao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeaq
  · apply takeCell
    · decide +kernel
    · exact part_eear
  · decide +kernel

theorem part_eebb : scan (.fork initial deck) 14 f_eebb 4 1144 4411 = true := by decide +kernel
theorem part_eebcb : scan (.fork initial deck) 13 f_eebcb 5 12144 44121 = true := by decide +kernel
theorem part_eebcc : scan (.fork initial deck) 13 f_eebcc 5 22144 44122 = true := by decide +kernel
theorem part_eebcd : scan (.fork initial deck) 13 f_eebcd 5 32144 44123 = true := by decide +kernel
theorem part_eebce : scan (.fork initial deck) 13 f_eebce 5 42144 44124 = true := by decide +kernel
theorem part_eebch : scan (.fork initial deck) 13 f_eebch 5 72144 44127 = true := by decide +kernel
theorem part_eebci : scan (.fork initial deck) 13 f_eebci 5 82144 44128 = true := by decide +kernel
theorem part_eebcj : scan (.fork initial deck) 13 f_eebcj 5 92144 44129 = true := by decide +kernel
theorem part_eebc : scan (.fork initial deck) 14 f_eebc 4 2144 4412 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eebcb
  · apply takeCell
    · decide +kernel
    · exact part_eebcc
  · apply takeCell
    · decide +kernel
    · exact part_eebcd
  · apply takeCell
    · decide +kernel
    · exact part_eebce
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eebch
  · apply takeCell
    · decide +kernel
    · exact part_eebci
  · apply takeCell
    · decide +kernel
    · exact part_eebcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eebd : scan (.fork initial deck) 14 f_eebd 4 3144 4413 = true := by decide +kernel
theorem part_eebf : scan (.fork initial deck) 14 f_eebf 4 5144 4415 = true := by decide +kernel
theorem part_eebg : scan (.fork initial deck) 14 f_eebg 4 6144 4416 = true := by decide +kernel
theorem part_eebh : scan (.fork initial deck) 14 f_eebh 4 7144 4417 = true := by decide +kernel
theorem part_eebi : scan (.fork initial deck) 14 f_eebi 4 8144 4418 = true := by decide +kernel
theorem part_eebj : scan (.fork initial deck) 14 f_eebj 4 9144 4419 = true := by decide +kernel
theorem part_eeb : scan (.fork initial deck) 15 f_eeb 3 144 441 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eebb
  · apply takeCell
    · decide +kernel
    · exact part_eebc
  · apply takeCell
    · decide +kernel
    · exact part_eebd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eebf
  · apply takeCell
    · decide +kernel
    · exact part_eebg
  · apply takeCell
    · decide +kernel
    · exact part_eebh
  · apply takeCell
    · decide +kernel
    · exact part_eebi
  · apply takeCell
    · decide +kernel
    · exact part_eebj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eeca : scan (.fork initial deck) 14 f_eeca 4 244 4420 = true := by decide +kernel
theorem part_eecb : scan (.fork initial deck) 14 f_eecb 4 1244 4421 = true := by decide +kernel
theorem part_eecc : scan (.fork initial deck) 14 f_eecc 4 2244 4422 = true := by decide +kernel
theorem part_eecd : scan (.fork initial deck) 14 f_eecd 4 3244 4423 = true := by decide +kernel
theorem part_eece : scan (.fork initial deck) 14 f_eece 4 4244 4424 = true := by decide +kernel
theorem part_eecg : scan (.fork initial deck) 14 f_eecg 4 6244 4426 = true := by decide +kernel
theorem part_eech : scan (.fork initial deck) 14 f_eech 4 7244 4427 = true := by decide +kernel
theorem part_eeci : scan (.fork initial deck) 14 f_eeci 4 8244 4428 = true := by decide +kernel
theorem part_eecj : scan (.fork initial deck) 14 f_eecj 4 9244 4429 = true := by decide +kernel
theorem part_eeck : scan (.fork initial deck) 14 f_eeck 4 10244 4430 = true := by decide +kernel
theorem part_eeco : scan (.fork initial deck) 14 f_eeco 4 14244 4434 = true := by decide +kernel
theorem part_eec : scan (.fork initial deck) 15 f_eec 3 244 442 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeca
  · apply takeCell
    · decide +kernel
    · exact part_eecb
  · apply takeCell
    · decide +kernel
    · exact part_eecc
  · apply takeCell
    · decide +kernel
    · exact part_eecd
  · apply takeCell
    · decide +kernel
    · exact part_eece
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eecg
  · apply takeCell
    · decide +kernel
    · exact part_eech
  · apply takeCell
    · decide +kernel
    · exact part_eeci
  · apply takeCell
    · decide +kernel
    · exact part_eecj
  · apply takeCell
    · decide +kernel
    · exact part_eeck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eed : scan (.fork initial deck) 15 f_eed 3 344 443 = true := by decide +kernel
theorem part_eeea : scan (.fork initial deck) 14 f_eeea 4 444 4440 = true := by decide +kernel
theorem part_eeed : scan (.fork initial deck) 14 f_eeed 4 3444 4443 = true := by decide +kernel
theorem part_eeeea : scan (.fork initial deck) 13 f_eeeea 5 4444 44440 = true := by decide +kernel
theorem part_eeeeb : scan (.fork initial deck) 13 f_eeeeb 5 14444 44441 = true := by decide +kernel
theorem part_eeeed : scan (.fork initial deck) 13 f_eeeed 5 34444 44443 = true := by decide +kernel
theorem part_eeeee : scan (.fork initial deck) 13 f_eeeee 5 44444 44444 = true := by decide +kernel
theorem part_eeeek : scan (.fork initial deck) 13 f_eeeek 5 104444 44450 = true := by decide +kernel
theorem part_eeee : scan (.fork initial deck) 14 f_eeee 4 4444 4444 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeeea
  · apply takeCell
    · decide +kernel
    · exact part_eeeeb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeed
  · apply takeCell
    · decide +kernel
    · exact part_eeeee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eeef : scan (.fork initial deck) 14 f_eeef 4 5444 4445 = true := by decide +kernel
theorem part_eeeg : scan (.fork initial deck) 14 f_eeeg 4 6444 4446 = true := by decide +kernel
theorem part_eeeh : scan (.fork initial deck) 14 f_eeeh 4 7444 4447 = true := by decide +kernel
theorem part_eeeia : scan (.fork initial deck) 13 f_eeeia 5 8444 44480 = true := by decide +kernel
theorem part_eeeie : scan (.fork initial deck) 13 f_eeeie 5 48444 44484 = true := by decide +kernel
theorem part_eeeig : scan (.fork initial deck) 13 f_eeeig 5 68444 44486 = true := by decide +kernel
theorem part_eeeii : scan (.fork initial deck) 13 f_eeeii 5 88444 44488 = true := by decide +kernel
theorem part_eeeio : scan (.fork initial deck) 13 f_eeeio 5 148444 44494 = true := by decide +kernel
theorem part_eeei : scan (.fork initial deck) 14 f_eeei 4 8444 4448 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeeia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eeej : scan (.fork initial deck) 14 f_eeej 4 9444 4449 = true := by decide +kernel
theorem part_eeek : scan (.fork initial deck) 14 f_eeek 4 10444 4450 = true := by decide +kernel
theorem part_eeem : scan (.fork initial deck) 14 f_eeem 4 12444 4452 = true := by decide +kernel
theorem part_eeen : scan (.fork initial deck) 14 f_eeen 4 13444 4453 = true := by decide +kernel
theorem part_eeeo : scan (.fork initial deck) 14 f_eeeo 4 14444 4454 = true := by decide +kernel
theorem part_eeeq : scan (.fork initial deck) 14 f_eeeq 4 16444 4456 = true := by decide +kernel
theorem part_eees : scan (.fork initial deck) 14 f_eees 4 18444 4458 = true := by decide +kernel
theorem part_eee : scan (.fork initial deck) 15 f_eee 3 444 444 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeea
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeed
  · apply takeCell
    · decide +kernel
    · exact part_eeee
  · apply takeCell
    · decide +kernel
    · exact part_eeef
  · apply takeCell
    · decide +kernel
    · exact part_eeeg
  · apply takeCell
    · decide +kernel
    · exact part_eeeh
  · apply takeCell
    · decide +kernel
    · exact part_eeei
  · apply takeCell
    · decide +kernel
    · exact part_eeej
  · apply takeCell
    · decide +kernel
    · exact part_eeek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeem
  · apply takeCell
    · decide +kernel
    · exact part_eeen
  · apply takeCell
    · decide +kernel
    · exact part_eeeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeeq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eees

theorem part_eefb : scan (.fork initial deck) 14 f_eefb 4 1544 4451 = true := by decide +kernel
theorem part_eefd : scan (.fork initial deck) 14 f_eefd 4 3544 4453 = true := by decide +kernel
theorem part_eefg : scan (.fork initial deck) 14 f_eefg 4 6544 4456 = true := by decide +kernel
theorem part_eefh : scan (.fork initial deck) 14 f_eefh 4 7544 4457 = true := by decide +kernel
theorem part_eefi : scan (.fork initial deck) 14 f_eefi 4 8544 4458 = true := by decide +kernel
theorem part_eefj : scan (.fork initial deck) 14 f_eefj 4 9544 4459 = true := by decide +kernel
theorem part_eefk : scan (.fork initial deck) 14 f_eefk 4 10544 4460 = true := by decide +kernel
theorem part_eefl : scan (.fork initial deck) 14 f_eefl 4 11544 4461 = true := by decide +kernel
theorem part_eefn : scan (.fork initial deck) 14 f_eefn 4 13544 4463 = true := by decide +kernel
theorem part_eefo : scan (.fork initial deck) 14 f_eefo 4 14544 4464 = true := by decide +kernel
theorem part_eefr : scan (.fork initial deck) 14 f_eefr 4 17544 4467 = true := by decide +kernel
theorem part_eef : scan (.fork initial deck) 15 f_eef 3 544 445 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eefb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eefd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eefg
  · apply takeCell
    · decide +kernel
    · exact part_eefh
  · apply takeCell
    · decide +kernel
    · exact part_eefi
  · apply takeCell
    · decide +kernel
    · exact part_eefj
  · apply takeCell
    · decide +kernel
    · exact part_eefk
  · apply takeCell
    · decide +kernel
    · exact part_eefl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eefn
  · apply takeCell
    · decide +kernel
    · exact part_eefo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eefr
  · decide +kernel

theorem part_eega : scan (.fork initial deck) 14 f_eega 4 644 4460 = true := by decide +kernel
theorem part_eegc : scan (.fork initial deck) 14 f_eegc 4 2644 4462 = true := by decide +kernel
theorem part_eegd : scan (.fork initial deck) 14 f_eegd 4 3644 4463 = true := by decide +kernel
theorem part_eegg : scan (.fork initial deck) 14 f_eegg 4 6644 4466 = true := by decide +kernel
theorem part_eegi : scan (.fork initial deck) 14 f_eegi 4 8644 4468 = true := by decide +kernel
theorem part_eegj : scan (.fork initial deck) 14 f_eegj 4 9644 4469 = true := by decide +kernel
theorem part_eegk : scan (.fork initial deck) 14 f_eegk 4 10644 4470 = true := by decide +kernel
theorem part_eegl : scan (.fork initial deck) 14 f_eegl 4 11644 4471 = true := by decide +kernel
theorem part_eegm : scan (.fork initial deck) 14 f_eegm 4 12644 4472 = true := by decide +kernel
theorem part_eegn : scan (.fork initial deck) 14 f_eegn 4 13644 4473 = true := by decide +kernel
theorem part_eego : scan (.fork initial deck) 14 f_eego 4 14644 4474 = true := by decide +kernel
theorem part_eegp : scan (.fork initial deck) 14 f_eegp 4 15644 4475 = true := by decide +kernel
theorem part_eegs : scan (.fork initial deck) 14 f_eegs 4 18644 4478 = true := by decide +kernel
theorem part_eeg : scan (.fork initial deck) 15 f_eeg 3 644 446 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eega
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eegc
  · apply takeCell
    · decide +kernel
    · exact part_eegd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eegg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eegi
  · apply takeCell
    · decide +kernel
    · exact part_eegj
  · apply takeCell
    · decide +kernel
    · exact part_eegk
  · apply takeCell
    · decide +kernel
    · exact part_eegl
  · apply takeCell
    · decide +kernel
    · exact part_eegm
  · apply takeCell
    · decide +kernel
    · exact part_eegn
  · apply takeCell
    · decide +kernel
    · exact part_eego
  · apply takeCell
    · decide +kernel
    · exact part_eegp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eegs

theorem part_eeha : scan (.fork initial deck) 14 f_eeha 4 744 4470 = true := by decide +kernel
theorem part_eehb : scan (.fork initial deck) 14 f_eehb 4 1744 4471 = true := by decide +kernel
theorem part_eehc : scan (.fork initial deck) 14 f_eehc 4 2744 4472 = true := by decide +kernel
theorem part_eehd : scan (.fork initial deck) 14 f_eehd 4 3744 4473 = true := by decide +kernel
theorem part_eehh : scan (.fork initial deck) 14 f_eehh 4 7744 4477 = true := by decide +kernel
theorem part_eehi : scan (.fork initial deck) 14 f_eehi 4 8744 4478 = true := by decide +kernel
theorem part_eehj : scan (.fork initial deck) 14 f_eehj 4 9744 4479 = true := by decide +kernel
theorem part_eehkgk : scan (.fork initial deck) 12 f_eehkgk 6 1070744 448070 = true := by decide +kernel
theorem part_eehkgn : scan (.fork initial deck) 12 f_eehkgn 6 1370744 448073 = true := by decide +kernel
theorem part_eehkg : scan (.fork initial deck) 13 f_eehkg 5 70744 44806 = true := by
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
    · exact part_eehkgk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eehkgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eehk : scan (.fork initial deck) 14 f_eehk 4 10744 4480 = true := by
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
    · exact part_eehkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eehl : scan (.fork initial deck) 14 f_eehl 4 11744 4481 = true := by decide +kernel
theorem part_eehm : scan (.fork initial deck) 14 f_eehm 4 12744 4482 = true := by decide +kernel
theorem part_eeho : scan (.fork initial deck) 14 f_eeho 4 14744 4484 = true := by decide +kernel
theorem part_eehp : scan (.fork initial deck) 14 f_eehp 4 15744 4485 = true := by decide +kernel
theorem part_eehq : scan (.fork initial deck) 14 f_eehq 4 16744 4486 = true := by decide +kernel
theorem part_eehr : scan (.fork initial deck) 14 f_eehr 4 17744 4487 = true := by decide +kernel
theorem part_eeh : scan (.fork initial deck) 15 f_eeh 3 744 447 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeha
  · apply takeCell
    · decide +kernel
    · exact part_eehb
  · apply takeCell
    · decide +kernel
    · exact part_eehc
  · apply takeCell
    · decide +kernel
    · exact part_eehd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eehh
  · apply takeCell
    · decide +kernel
    · exact part_eehi
  · apply takeCell
    · decide +kernel
    · exact part_eehj
  · apply takeCell
    · decide +kernel
    · exact part_eehk
  · apply takeCell
    · decide +kernel
    · exact part_eehl
  · apply takeCell
    · decide +kernel
    · exact part_eehm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeho
  · apply takeCell
    · decide +kernel
    · exact part_eehp
  · apply takeCell
    · decide +kernel
    · exact part_eehq
  · apply takeCell
    · decide +kernel
    · exact part_eehr
  · decide +kernel

theorem part_eeia : scan (.fork initial deck) 14 f_eeia 4 844 4480 = true := by decide +kernel
theorem part_eeie : scan (.fork initial deck) 14 f_eeie 4 4844 4484 = true := by decide +kernel
theorem part_eeif : scan (.fork initial deck) 14 f_eeif 4 5844 4485 = true := by decide +kernel
theorem part_eeih : scan (.fork initial deck) 14 f_eeih 4 7844 4487 = true := by decide +kernel
theorem part_eeii : scan (.fork initial deck) 14 f_eeii 4 8844 4488 = true := by decide +kernel
theorem part_eeij : scan (.fork initial deck) 14 f_eeij 4 9844 4489 = true := by decide +kernel
theorem part_eeik : scan (.fork initial deck) 14 f_eeik 4 10844 4490 = true := by decide +kernel
theorem part_eeil : scan (.fork initial deck) 14 f_eeil 4 11844 4491 = true := by decide +kernel
theorem part_eeim : scan (.fork initial deck) 14 f_eeim 4 12844 4492 = true := by decide +kernel
theorem part_eeio : scan (.fork initial deck) 14 f_eeio 4 14844 4494 = true := by decide +kernel
theorem part_eeip : scan (.fork initial deck) 14 f_eeip 4 15844 4495 = true := by decide +kernel
theorem part_eeiqi : scan (.fork initial deck) 13 f_eeiqi 5 96844 44968 = true := by decide +kernel
theorem part_eeiqj : scan (.fork initial deck) 13 f_eeiqj 5 106844 44969 = true := by decide +kernel
theorem part_eeiqk : scan (.fork initial deck) 13 f_eeiqk 5 116844 44970 = true := by decide +kernel
theorem part_eeiqm : scan (.fork initial deck) 13 f_eeiqm 5 136844 44972 = true := by decide +kernel
theorem part_eeiqq : scan (.fork initial deck) 13 f_eeiqq 5 176844 44976 = true := by decide +kernel
theorem part_eeiqr : scan (.fork initial deck) 13 f_eeiqr 5 186844 44977 = true := by decide +kernel
theorem part_eeiqs : scan (.fork initial deck) 13 f_eeiqs 5 196844 44978 = true := by decide +kernel
theorem part_eeiq : scan (.fork initial deck) 14 f_eeiq 4 16844 4496 = true := by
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
    · exact part_eeiqi
  · apply takeCell
    · decide +kernel
    · exact part_eeiqj
  · apply takeCell
    · decide +kernel
    · exact part_eeiqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeiqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeiqq
  · apply takeCell
    · decide +kernel
    · exact part_eeiqr
  · apply takeCell
    · decide +kernel
    · exact part_eeiqs

theorem part_eeir : scan (.fork initial deck) 14 f_eeir 4 17844 4497 = true := by decide +kernel
theorem part_eeis : scan (.fork initial deck) 14 f_eeis 4 18844 4498 = true := by decide +kernel
theorem part_eei : scan (.fork initial deck) 15 f_eei 3 844 448 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeie
  · apply takeCell
    · decide +kernel
    · exact part_eeif
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeih
  · apply takeCell
    · decide +kernel
    · exact part_eeii
  · apply takeCell
    · decide +kernel
    · exact part_eeij
  · apply takeCell
    · decide +kernel
    · exact part_eeik
  · apply takeCell
    · decide +kernel
    · exact part_eeil
  · apply takeCell
    · decide +kernel
    · exact part_eeim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeio
  · apply takeCell
    · decide +kernel
    · exact part_eeip
  · apply takeCell
    · decide +kernel
    · exact part_eeiq
  · apply takeCell
    · decide +kernel
    · exact part_eeir
  · apply takeCell
    · decide +kernel
    · exact part_eeis

theorem part_eeja : scan (.fork initial deck) 14 f_eeja 4 944 4490 = true := by decide +kernel
theorem part_eejb : scan (.fork initial deck) 14 f_eejb 4 1944 4491 = true := by decide +kernel
theorem part_eejd : scan (.fork initial deck) 14 f_eejd 4 3944 4493 = true := by decide +kernel
theorem part_eejf : scan (.fork initial deck) 14 f_eejf 4 5944 4495 = true := by decide +kernel
theorem part_eejg : scan (.fork initial deck) 14 f_eejg 4 6944 4496 = true := by decide +kernel
theorem part_eeji : scan (.fork initial deck) 14 f_eeji 4 8944 4498 = true := by decide +kernel
theorem part_eejja : scan (.fork initial deck) 13 f_eejja 5 9944 44990 = true := by decide +kernel
theorem part_eejjc : scan (.fork initial deck) 13 f_eejjc 5 29944 44992 = true := by decide +kernel
theorem part_eejjf : scan (.fork initial deck) 13 f_eejjf 5 59944 44995 = true := by decide +kernel
theorem part_eejji : scan (.fork initial deck) 13 f_eejji 5 89944 44998 = true := by decide +kernel
theorem part_eejjj : scan (.fork initial deck) 13 f_eejjj 5 99944 44999 = true := by decide +kernel
theorem part_eejj : scan (.fork initial deck) 14 f_eejj 4 9944 4499 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eejja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eejjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eejjf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eejji
  · apply takeCell
    · decide +kernel
    · exact part_eejjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eejk : scan (.fork initial deck) 14 f_eejk 4 10944 4500 = true := by decide +kernel
theorem part_eejl : scan (.fork initial deck) 14 f_eejl 4 11944 4501 = true := by decide +kernel
theorem part_eejm : scan (.fork initial deck) 14 f_eejm 4 12944 4502 = true := by decide +kernel
theorem part_eejn : scan (.fork initial deck) 14 f_eejn 4 13944 4503 = true := by decide +kernel
theorem part_eejo : scan (.fork initial deck) 14 f_eejo 4 14944 4504 = true := by decide +kernel
theorem part_eejr : scan (.fork initial deck) 14 f_eejr 4 17944 4507 = true := by decide +kernel
theorem part_eejs : scan (.fork initial deck) 14 f_eejs 4 18944 4508 = true := by decide +kernel
theorem part_eej : scan (.fork initial deck) 15 f_eej 3 944 449 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeja
  · apply takeCell
    · decide +kernel
    · exact part_eejb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eejd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eejf
  · apply takeCell
    · decide +kernel
    · exact part_eejg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeji
  · apply takeCell
    · decide +kernel
    · exact part_eejj
  · apply takeCell
    · decide +kernel
    · exact part_eejk
  · apply takeCell
    · decide +kernel
    · exact part_eejl
  · apply takeCell
    · decide +kernel
    · exact part_eejm
  · apply takeCell
    · decide +kernel
    · exact part_eejn
  · apply takeCell
    · decide +kernel
    · exact part_eejo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eejr
  · apply takeCell
    · decide +kernel
    · exact part_eejs

theorem part_eeka : scan (.fork initial deck) 14 f_eeka 4 1044 4500 = true := by decide +kernel
theorem part_eekb : scan (.fork initial deck) 14 f_eekb 4 2044 4501 = true := by decide +kernel
theorem part_eekc : scan (.fork initial deck) 14 f_eekc 4 3044 4502 = true := by decide +kernel
theorem part_eekdd : scan (.fork initial deck) 13 f_eekdd 5 34044 45033 = true := by decide +kernel
theorem part_eekdf : scan (.fork initial deck) 13 f_eekdf 5 54044 45035 = true := by decide +kernel
theorem part_eekdh : scan (.fork initial deck) 13 f_eekdh 5 74044 45037 = true := by decide +kernel
theorem part_eekdk : scan (.fork initial deck) 13 f_eekdk 5 104044 45040 = true := by decide +kernel
theorem part_eekdo : scan (.fork initial deck) 13 f_eekdo 5 144044 45044 = true := by decide +kernel
theorem part_eekd : scan (.fork initial deck) 14 f_eekd 4 4044 4503 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekdd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekdh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekdo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eekh : scan (.fork initial deck) 14 f_eekh 4 8044 4507 = true := by decide +kernel
theorem part_eekj : scan (.fork initial deck) 14 f_eekj 4 10044 4509 = true := by decide +kernel
theorem part_eekm : scan (.fork initial deck) 14 f_eekm 4 13044 4512 = true := by decide +kernel
theorem part_eeko : scan (.fork initial deck) 14 f_eeko 4 15044 4514 = true := by decide +kernel
theorem part_eek : scan (.fork initial deck) 15 f_eek 3 1044 450 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eeka
  · apply takeCell
    · decide +kernel
    · exact part_eekb
  · apply takeCell
    · decide +kernel
    · exact part_eekc
  · apply takeCell
    · decide +kernel
    · exact part_eekd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eekm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eel : scan (.fork initial deck) 15 f_eel 3 1144 451 = true := by decide +kernel
theorem part_eeme : scan (.fork initial deck) 14 f_eeme 4 5244 4524 = true := by decide +kernel
theorem part_eemk : scan (.fork initial deck) 14 f_eemk 4 11244 4530 = true := by decide +kernel
theorem part_eeml : scan (.fork initial deck) 14 f_eeml 4 12244 4531 = true := by decide +kernel
theorem part_eemm : scan (.fork initial deck) 14 f_eemm 4 13244 4532 = true := by decide +kernel
theorem part_eemo : scan (.fork initial deck) 14 f_eemo 4 15244 4534 = true := by decide +kernel
theorem part_eemq : scan (.fork initial deck) 14 f_eemq 4 17244 4536 = true := by decide +kernel
theorem part_eem : scan (.fork initial deck) 15 f_eem 3 1244 452 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eemk
  · apply takeCell
    · decide +kernel
    · exact part_eeml
  · apply takeCell
    · decide +kernel
    · exact part_eemm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eemo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eemq
  · decide +kernel
  · decide +kernel

theorem part_eena : scan (.fork initial deck) 14 f_eena 4 1344 4530 = true := by decide +kernel
theorem part_eenb : scan (.fork initial deck) 14 f_eenb 4 2344 4531 = true := by decide +kernel
theorem part_eene : scan (.fork initial deck) 14 f_eene 4 5344 4534 = true := by decide +kernel
theorem part_eenf : scan (.fork initial deck) 14 f_eenf 4 6344 4535 = true := by decide +kernel
theorem part_eenj : scan (.fork initial deck) 14 f_eenj 4 10344 4539 = true := by decide +kernel
theorem part_eenl : scan (.fork initial deck) 14 f_eenl 4 12344 4541 = true := by decide +kernel
theorem part_eenn : scan (.fork initial deck) 14 f_eenn 4 14344 4543 = true := by decide +kernel
theorem part_een : scan (.fork initial deck) 15 f_een 3 1344 453 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eena
  · apply takeCell
    · decide +kernel
    · exact part_eenb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eene
  · apply takeCell
    · decide +kernel
    · exact part_eenf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eenj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eenl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eenn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eeoc : scan (.fork initial deck) 14 f_eeoc 4 3444 4542 = true := by decide +kernel
theorem part_eeod : scan (.fork initial deck) 14 f_eeod 4 4444 4543 = true := by decide +kernel
theorem part_eeoe : scan (.fork initial deck) 14 f_eeoe 4 5444 4544 = true := by decide +kernel
theorem part_eeog : scan (.fork initial deck) 14 f_eeog 4 7444 4546 = true := by decide +kernel
theorem part_eeom : scan (.fork initial deck) 14 f_eeom 4 13444 4552 = true := by decide +kernel
theorem part_eeoq : scan (.fork initial deck) 14 f_eeoq 4 17444 4556 = true := by decide +kernel
theorem part_eeos : scan (.fork initial deck) 14 f_eeos 4 19444 4558 = true := by decide +kernel
theorem part_eeo : scan (.fork initial deck) 15 f_eeo 3 1444 454 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeoc
  · apply takeCell
    · decide +kernel
    · exact part_eeod
  · apply takeCell
    · decide +kernel
    · exact part_eeoe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeog
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeom
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eeos

theorem part_eep : scan (.fork initial deck) 15 f_eep 3 1544 455 = true := by decide +kernel
theorem part_eeq : scan (.fork initial deck) 15 f_eeq 3 1644 456 = true := by decide +kernel
theorem part_eer : scan (.fork initial deck) 15 f_eer 3 1744 457 = true := by decide +kernel
theorem part_ees : scan (.fork initial deck) 15 f_ees 3 1844 458 = true := by decide +kernel
theorem part_ee : scan (.fork initial deck) 16 f_ee 2 44 44 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eea
  · apply takeCell
    · decide +kernel
    · exact part_eeb
  · apply takeCell
    · decide +kernel
    · exact part_eec
  · apply takeCell
    · decide +kernel
    · exact part_eed
  · apply takeCell
    · decide +kernel
    · exact part_eee
  · apply takeCell
    · decide +kernel
    · exact part_eef
  · apply takeCell
    · decide +kernel
    · exact part_eeg
  · apply takeCell
    · decide +kernel
    · exact part_eeh
  · apply takeCell
    · decide +kernel
    · exact part_eei
  · apply takeCell
    · decide +kernel
    · exact part_eej
  · apply takeCell
    · decide +kernel
    · exact part_eek
  · apply takeCell
    · decide +kernel
    · exact part_eel
  · apply takeCell
    · decide +kernel
    · exact part_eem
  · apply takeCell
    · decide +kernel
    · exact part_een
  · apply takeCell
    · decide +kernel
    · exact part_eeo
  · apply takeCell
    · decide +kernel
    · exact part_eep
  · apply takeCell
    · decide +kernel
    · exact part_eeq
  · apply takeCell
    · decide +kernel
    · exact part_eer
  · apply takeCell
    · decide +kernel
    · exact part_ees

theorem part_efa : scan (.fork initial deck) 15 f_efa 3 54 450 = true := by decide +kernel
theorem part_efba : scan (.fork initial deck) 14 f_efba 4 154 4510 = true := by decide +kernel
theorem part_efbb : scan (.fork initial deck) 14 f_efbb 4 1154 4511 = true := by decide +kernel
theorem part_efbc : scan (.fork initial deck) 14 f_efbc 4 2154 4512 = true := by decide +kernel
theorem part_efbd : scan (.fork initial deck) 14 f_efbd 4 3154 4513 = true := by decide +kernel
theorem part_efbf : scan (.fork initial deck) 14 f_efbf 4 5154 4515 = true := by decide +kernel
theorem part_efbg : scan (.fork initial deck) 14 f_efbg 4 6154 4516 = true := by decide +kernel
theorem part_efbh : scan (.fork initial deck) 14 f_efbh 4 7154 4517 = true := by decide +kernel
theorem part_efbj : scan (.fork initial deck) 14 f_efbj 4 9154 4519 = true := by decide +kernel
theorem part_efbp : scan (.fork initial deck) 14 f_efbp 4 15154 4525 = true := by decide +kernel
theorem part_efb : scan (.fork initial deck) 15 f_efb 3 154 451 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_efba
  · apply takeCell
    · decide +kernel
    · exact part_efbb
  · apply takeCell
    · decide +kernel
    · exact part_efbc
  · apply takeCell
    · decide +kernel
    · exact part_efbd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efbf
  · apply takeCell
    · decide +kernel
    · exact part_efbg
  · apply takeCell
    · decide +kernel
    · exact part_efbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efbj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efbp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efcb : scan (.fork initial deck) 14 f_efcb 4 1254 4521 = true := by decide +kernel
theorem part_efcc : scan (.fork initial deck) 14 f_efcc 4 2254 4522 = true := by decide +kernel
theorem part_efce : scan (.fork initial deck) 14 f_efce 4 4254 4524 = true := by decide +kernel
theorem part_efcf : scan (.fork initial deck) 14 f_efcf 4 5254 4525 = true := by decide +kernel
theorem part_efcg : scan (.fork initial deck) 14 f_efcg 4 6254 4526 = true := by decide +kernel
theorem part_efch : scan (.fork initial deck) 14 f_efch 4 7254 4527 = true := by decide +kernel
theorem part_efci : scan (.fork initial deck) 14 f_efci 4 8254 4528 = true := by decide +kernel
theorem part_efcj : scan (.fork initial deck) 14 f_efcj 4 9254 4529 = true := by decide +kernel
theorem part_efck : scan (.fork initial deck) 14 f_efck 4 10254 4530 = true := by decide +kernel
theorem part_efc : scan (.fork initial deck) 15 f_efc 3 254 452 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efcb
  · apply takeCell
    · decide +kernel
    · exact part_efcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efce
  · apply takeCell
    · decide +kernel
    · exact part_efcf
  · apply takeCell
    · decide +kernel
    · exact part_efcg
  · apply takeCell
    · decide +kernel
    · exact part_efch
  · apply takeCell
    · decide +kernel
    · exact part_efci
  · apply takeCell
    · decide +kernel
    · exact part_efcj
  · apply takeCell
    · decide +kernel
    · exact part_efck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efda : scan (.fork initial deck) 14 f_efda 4 354 4530 = true := by decide +kernel
theorem part_efdc : scan (.fork initial deck) 14 f_efdc 4 2354 4532 = true := by decide +kernel
theorem part_efdd : scan (.fork initial deck) 14 f_efdd 4 3354 4533 = true := by decide +kernel
theorem part_efde : scan (.fork initial deck) 14 f_efde 4 4354 4534 = true := by decide +kernel
theorem part_efdf : scan (.fork initial deck) 14 f_efdf 4 5354 4535 = true := by decide +kernel
theorem part_efdh : scan (.fork initial deck) 14 f_efdh 4 7354 4537 = true := by decide +kernel
theorem part_efdi : scan (.fork initial deck) 14 f_efdi 4 8354 4538 = true := by decide +kernel
theorem part_efd : scan (.fork initial deck) 15 f_efd 3 354 453 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_efda
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efdc
  · apply takeCell
    · decide +kernel
    · exact part_efdd
  · apply takeCell
    · decide +kernel
    · exact part_efde
  · apply takeCell
    · decide +kernel
    · exact part_efdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efdh
  · apply takeCell
    · decide +kernel
    · exact part_efdi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efed : scan (.fork initial deck) 14 f_efed 4 3454 4543 = true := by decide +kernel
theorem part_efee : scan (.fork initial deck) 14 f_efee 4 4454 4544 = true := by decide +kernel
theorem part_efef : scan (.fork initial deck) 14 f_efef 4 5454 4545 = true := by decide +kernel
theorem part_efeg : scan (.fork initial deck) 14 f_efeg 4 6454 4546 = true := by decide +kernel
theorem part_efeh : scan (.fork initial deck) 14 f_efeh 4 7454 4547 = true := by decide +kernel
theorem part_efei : scan (.fork initial deck) 14 f_efei 4 8454 4548 = true := by decide +kernel
theorem part_efej : scan (.fork initial deck) 14 f_efej 4 9454 4549 = true := by decide +kernel
theorem part_efel : scan (.fork initial deck) 14 f_efel 4 11454 4551 = true := by decide +kernel
theorem part_efe : scan (.fork initial deck) 15 f_efe 3 454 454 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efed
  · apply takeCell
    · decide +kernel
    · exact part_efee
  · apply takeCell
    · decide +kernel
    · exact part_efef
  · apply takeCell
    · decide +kernel
    · exact part_efeg
  · apply takeCell
    · decide +kernel
    · exact part_efeh
  · apply takeCell
    · decide +kernel
    · exact part_efei
  · apply takeCell
    · decide +kernel
    · exact part_efej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_effe : scan (.fork initial deck) 14 f_effe 4 4554 4554 = true := by decide +kernel
theorem part_efff : scan (.fork initial deck) 14 f_efff 4 5554 4555 = true := by decide +kernel
theorem part_effg : scan (.fork initial deck) 14 f_effg 4 6554 4556 = true := by decide +kernel
theorem part_effh : scan (.fork initial deck) 14 f_effh 4 7554 4557 = true := by decide +kernel
theorem part_effi : scan (.fork initial deck) 14 f_effi 4 8554 4558 = true := by decide +kernel
theorem part_effj : scan (.fork initial deck) 14 f_effj 4 9554 4559 = true := by decide +kernel
theorem part_effk : scan (.fork initial deck) 14 f_effk 4 10554 4560 = true := by decide +kernel
theorem part_effl : scan (.fork initial deck) 14 f_effl 4 11554 4561 = true := by decide +kernel
theorem part_effm : scan (.fork initial deck) 14 f_effm 4 12554 4562 = true := by decide +kernel
theorem part_eff : scan (.fork initial deck) 15 f_eff 3 554 455 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_effe
  · apply takeCell
    · decide +kernel
    · exact part_efff
  · apply takeCell
    · decide +kernel
    · exact part_effg
  · apply takeCell
    · decide +kernel
    · exact part_effh
  · apply takeCell
    · decide +kernel
    · exact part_effi
  · apply takeCell
    · decide +kernel
    · exact part_effj
  · apply takeCell
    · decide +kernel
    · exact part_effk
  · apply takeCell
    · decide +kernel
    · exact part_effl
  · apply takeCell
    · decide +kernel
    · exact part_effm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efgc : scan (.fork initial deck) 14 f_efgc 4 2654 4562 = true := by decide +kernel
theorem part_efgf : scan (.fork initial deck) 14 f_efgf 4 5654 4565 = true := by decide +kernel
theorem part_efgj : scan (.fork initial deck) 14 f_efgj 4 9654 4569 = true := by decide +kernel
theorem part_efgk : scan (.fork initial deck) 14 f_efgk 4 10654 4570 = true := by decide +kernel
theorem part_efgm : scan (.fork initial deck) 14 f_efgm 4 12654 4572 = true := by decide +kernel
theorem part_efg : scan (.fork initial deck) 15 f_efg 3 654 456 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efgc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efgf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efgj
  · apply takeCell
    · decide +kernel
    · exact part_efgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efhh : scan (.fork initial deck) 14 f_efhh 4 7754 4577 = true := by decide +kernel
theorem part_efhi : scan (.fork initial deck) 14 f_efhi 4 8754 4578 = true := by decide +kernel
theorem part_efhj : scan (.fork initial deck) 14 f_efhj 4 9754 4579 = true := by decide +kernel
theorem part_efhl : scan (.fork initial deck) 14 f_efhl 4 11754 4581 = true := by decide +kernel
theorem part_efh : scan (.fork initial deck) 15 f_efh 3 754 457 = true := by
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
    · exact part_efhh
  · apply takeCell
    · decide +kernel
    · exact part_efhi
  · apply takeCell
    · decide +kernel
    · exact part_efhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efi : scan (.fork initial deck) 15 f_efi 3 854 458 = true := by decide +kernel
theorem part_efjc : scan (.fork initial deck) 14 f_efjc 4 2954 4592 = true := by decide +kernel
theorem part_efjj : scan (.fork initial deck) 14 f_efjj 4 9954 4599 = true := by decide +kernel
theorem part_efjn : scan (.fork initial deck) 14 f_efjn 4 13954 4603 = true := by decide +kernel
theorem part_efj : scan (.fork initial deck) 15 f_efj 3 954 459 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efjc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_efk : scan (.fork initial deck) 15 f_efk 3 1054 460 = true := by decide +kernel
theorem part_efl : scan (.fork initial deck) 15 f_efl 3 1154 461 = true := by decide +kernel
theorem part_efn : scan (.fork initial deck) 15 f_efn 3 1354 463 = true := by decide +kernel
theorem part_efo : scan (.fork initial deck) 15 f_efo 3 1454 464 = true := by decide +kernel
theorem part_efp : scan (.fork initial deck) 15 f_efp 3 1554 465 = true := by decide +kernel
theorem part_ef : scan (.fork initial deck) 16 f_ef 2 54 45 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_efa
  · apply takeCell
    · decide +kernel
    · exact part_efb
  · apply takeCell
    · decide +kernel
    · exact part_efc
  · apply takeCell
    · decide +kernel
    · exact part_efd
  · apply takeCell
    · decide +kernel
    · exact part_efe
  · apply takeCell
    · decide +kernel
    · exact part_eff
  · apply takeCell
    · decide +kernel
    · exact part_efg
  · apply takeCell
    · decide +kernel
    · exact part_efh
  · apply takeCell
    · decide +kernel
    · exact part_efi
  · apply takeCell
    · decide +kernel
    · exact part_efj
  · apply takeCell
    · decide +kernel
    · exact part_efk
  · apply takeCell
    · decide +kernel
    · exact part_efl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_efn
  · apply takeCell
    · decide +kernel
    · exact part_efo
  · apply takeCell
    · decide +kernel
    · exact part_efp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ega : scan (.fork initial deck) 15 f_ega 3 64 460 = true := by decide +kernel
theorem part_egb : scan (.fork initial deck) 15 f_egb 3 164 461 = true := by decide +kernel
theorem part_egc : scan (.fork initial deck) 15 f_egc 3 264 462 = true := by decide +kernel
theorem part_ege : scan (.fork initial deck) 15 f_ege 3 464 464 = true := by decide +kernel
theorem part_egf : scan (.fork initial deck) 15 f_egf 3 564 465 = true := by decide +kernel
theorem part_egge : scan (.fork initial deck) 14 f_egge 4 4664 4664 = true := by decide +kernel
theorem part_eggg : scan (.fork initial deck) 14 f_eggg 4 6664 4666 = true := by decide +kernel
theorem part_eggi : scan (.fork initial deck) 14 f_eggi 4 8664 4668 = true := by decide +kernel
theorem part_eggp : scan (.fork initial deck) 14 f_eggp 4 15664 4675 = true := by decide +kernel
theorem part_egg : scan (.fork initial deck) 15 f_egg 3 664 466 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_egge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eggg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eggi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eggp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_egh : scan (.fork initial deck) 15 f_egh 3 764 467 = true := by decide +kernel
theorem part_egi : scan (.fork initial deck) 15 f_egi 3 864 468 = true := by decide +kernel
theorem part_egj : scan (.fork initial deck) 15 f_egj 3 964 469 = true := by decide +kernel
theorem part_egk : scan (.fork initial deck) 15 f_egk 3 1064 470 = true := by decide +kernel
theorem part_egl : scan (.fork initial deck) 15 f_egl 3 1164 471 = true := by decide +kernel
theorem part_egm : scan (.fork initial deck) 15 f_egm 3 1264 472 = true := by decide +kernel
theorem part_ego : scan (.fork initial deck) 15 f_ego 3 1464 474 = true := by decide +kernel
theorem part_egp : scan (.fork initial deck) 15 f_egp 3 1564 475 = true := by decide +kernel
theorem part_egq : scan (.fork initial deck) 15 f_egq 3 1664 476 = true := by decide +kernel
theorem part_eg : scan (.fork initial deck) 16 f_eg 2 64 46 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ega
  · apply takeCell
    · decide +kernel
    · exact part_egb
  · apply takeCell
    · decide +kernel
    · exact part_egc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ege
  · apply takeCell
    · decide +kernel
    · exact part_egf
  · apply takeCell
    · decide +kernel
    · exact part_egg
  · apply takeCell
    · decide +kernel
    · exact part_egh
  · apply takeCell
    · decide +kernel
    · exact part_egi
  · apply takeCell
    · decide +kernel
    · exact part_egj
  · apply takeCell
    · decide +kernel
    · exact part_egk
  · apply takeCell
    · decide +kernel
    · exact part_egl
  · apply takeCell
    · decide +kernel
    · exact part_egm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ego
  · apply takeCell
    · decide +kernel
    · exact part_egp
  · apply takeCell
    · decide +kernel
    · exact part_egq
  · decide +kernel
  · decide +kernel

theorem part_ehf : scan (.fork initial deck) 15 f_ehf 3 574 475 = true := by decide +kernel
theorem part_ehh : scan (.fork initial deck) 15 f_ehh 3 774 477 = true := by decide +kernel
theorem part_ehi : scan (.fork initial deck) 15 f_ehi 3 874 478 = true := by decide +kernel
theorem part_ehjb : scan (.fork initial deck) 14 f_ehjb 4 1974 4791 = true := by decide +kernel
theorem part_ehjc : scan (.fork initial deck) 14 f_ehjc 4 2974 4792 = true := by decide +kernel
theorem part_ehjd : scan (.fork initial deck) 14 f_ehjd 4 3974 4793 = true := by decide +kernel
theorem part_ehjf : scan (.fork initial deck) 14 f_ehjf 4 5974 4795 = true := by decide +kernel
theorem part_ehjh : scan (.fork initial deck) 14 f_ehjh 4 7974 4797 = true := by decide +kernel
theorem part_ehjj : scan (.fork initial deck) 14 f_ehjj 4 9974 4799 = true := by decide +kernel
theorem part_ehj : scan (.fork initial deck) 15 f_ehj 3 974 479 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ehjb
  · apply takeCell
    · decide +kernel
    · exact part_ehjc
  · apply takeCell
    · decide +kernel
    · exact part_ehjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ehjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ehjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ehjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eh : scan (.fork initial deck) 16 f_eh 2 74 47 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ehf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ehh
  · apply takeCell
    · decide +kernel
    · exact part_ehi
  · apply takeCell
    · decide +kernel
    · exact part_ehj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eia : scan (.fork initial deck) 15 f_eia 3 84 480 = true := by decide +kernel
theorem part_eid : scan (.fork initial deck) 15 f_eid 3 384 483 = true := by decide +kernel
theorem part_eie : scan (.fork initial deck) 15 f_eie 3 484 484 = true := by decide +kernel
theorem part_eif : scan (.fork initial deck) 15 f_eif 3 584 485 = true := by decide +kernel
theorem part_eig : scan (.fork initial deck) 15 f_eig 3 684 486 = true := by decide +kernel
theorem part_eiie : scan (.fork initial deck) 14 f_eiie 4 4884 4884 = true := by decide +kernel
theorem part_eiii : scan (.fork initial deck) 14 f_eiii 4 8884 4888 = true := by decide +kernel
theorem part_eiim : scan (.fork initial deck) 14 f_eiim 4 12884 4892 = true := by decide +kernel
theorem part_eiiq : scan (.fork initial deck) 14 f_eiiq 4 16884 4896 = true := by decide +kernel
theorem part_eii : scan (.fork initial deck) 15 f_eii 3 884 488 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eiie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eiii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eiim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eiiq
  · decide +kernel
  · decide +kernel

theorem part_eij : scan (.fork initial deck) 15 f_eij 3 984 489 = true := by decide +kernel
theorem part_eikc : scan (.fork initial deck) 14 f_eikc 4 3084 4902 = true := by decide +kernel
theorem part_eikh : scan (.fork initial deck) 14 f_eikh 4 8084 4907 = true := by decide +kernel
theorem part_eikl : scan (.fork initial deck) 14 f_eikl 4 12084 4911 = true := by decide +kernel
theorem part_eikm : scan (.fork initial deck) 14 f_eikm 4 13084 4912 = true := by decide +kernel
theorem part_eik : scan (.fork initial deck) 15 f_eik 3 1084 490 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eikc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eikh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eikl
  · apply takeCell
    · decide +kernel
    · exact part_eikm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eimi : scan (.fork initial deck) 14 f_eimi 4 9284 4928 = true := by decide +kernel
theorem part_eimm : scan (.fork initial deck) 14 f_eimm 4 13284 4932 = true := by decide +kernel
theorem part_eimo : scan (.fork initial deck) 14 f_eimo 4 15284 4934 = true := by decide +kernel
theorem part_eimp : scan (.fork initial deck) 14 f_eimp 4 16284 4935 = true := by decide +kernel
theorem part_eimq : scan (.fork initial deck) 14 f_eimq 4 17284 4936 = true := by decide +kernel
theorem part_eimr : scan (.fork initial deck) 14 f_eimr 4 18284 4937 = true := by decide +kernel
theorem part_eims : scan (.fork initial deck) 14 f_eims 4 19284 4938 = true := by decide +kernel
theorem part_eim : scan (.fork initial deck) 15 f_eim 3 1284 492 = true := by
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
    · exact part_eimi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eimm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eimo
  · apply takeCell
    · decide +kernel
    · exact part_eimp
  · apply takeCell
    · decide +kernel
    · exact part_eimq
  · apply takeCell
    · decide +kernel
    · exact part_eimr
  · apply takeCell
    · decide +kernel
    · exact part_eims

theorem part_einf : scan (.fork initial deck) 14 f_einf 4 6384 4935 = true := by decide +kernel
theorem part_einn : scan (.fork initial deck) 14 f_einn 4 14384 4943 = true := by decide +kernel
theorem part_einr : scan (.fork initial deck) 14 f_einr 4 18384 4947 = true := by decide +kernel
theorem part_ein : scan (.fork initial deck) 15 f_ein 3 1384 493 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_einf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_einn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_einr
  · decide +kernel

theorem part_eio : scan (.fork initial deck) 15 f_eio 3 1484 494 = true := by decide +kernel
theorem part_eiq : scan (.fork initial deck) 15 f_eiq 3 1684 496 = true := by decide +kernel
theorem part_eir : scan (.fork initial deck) 15 f_eir 3 1784 497 = true := by decide +kernel
theorem part_eisc : scan (.fork initial deck) 14 f_eisc 4 3884 4982 = true := by decide +kernel
theorem part_eisk : scan (.fork initial deck) 14 f_eisk 4 11884 4990 = true := by decide +kernel
theorem part_eism : scan (.fork initial deck) 14 f_eism 4 13884 4992 = true := by decide +kernel
theorem part_eiss : scan (.fork initial deck) 14 f_eiss 4 19884 4998 = true := by decide +kernel
theorem part_eis : scan (.fork initial deck) 15 f_eis 3 1884 498 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eisc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eisk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eism
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eiss

theorem part_ei : scan (.fork initial deck) 16 f_ei 2 84 48 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eia
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eid
  · apply takeCell
    · decide +kernel
    · exact part_eie
  · apply takeCell
    · decide +kernel
    · exact part_eif
  · apply takeCell
    · decide +kernel
    · exact part_eig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eii
  · apply takeCell
    · decide +kernel
    · exact part_eij
  · apply takeCell
    · decide +kernel
    · exact part_eik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eim
  · apply takeCell
    · decide +kernel
    · exact part_ein
  · apply takeCell
    · decide +kernel
    · exact part_eio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eiq
  · apply takeCell
    · decide +kernel
    · exact part_eir
  · apply takeCell
    · decide +kernel
    · exact part_eis

theorem part_eja : scan (.fork initial deck) 15 f_eja 3 94 490 = true := by decide +kernel
theorem part_ejbb : scan (.fork initial deck) 14 f_ejbb 4 1194 4911 = true := by decide +kernel
theorem part_ejbc : scan (.fork initial deck) 14 f_ejbc 4 2194 4912 = true := by decide +kernel
theorem part_ejbd : scan (.fork initial deck) 14 f_ejbd 4 3194 4913 = true := by decide +kernel
theorem part_ejbg : scan (.fork initial deck) 14 f_ejbg 4 6194 4916 = true := by decide +kernel
theorem part_ejbj : scan (.fork initial deck) 14 f_ejbj 4 9194 4919 = true := by decide +kernel
theorem part_ejbk : scan (.fork initial deck) 14 f_ejbk 4 10194 4920 = true := by decide +kernel
theorem part_ejb : scan (.fork initial deck) 15 f_ejb 3 194 491 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejbb
  · apply takeCell
    · decide +kernel
    · exact part_ejbc
  · apply takeCell
    · decide +kernel
    · exact part_ejbd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejbg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejbj
  · apply takeCell
    · decide +kernel
    · exact part_ejbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejc : scan (.fork initial deck) 15 f_ejc 3 294 492 = true := by decide +kernel
theorem part_ejd : scan (.fork initial deck) 15 f_ejd 3 394 493 = true := by decide +kernel
theorem part_eje : scan (.fork initial deck) 15 f_eje 3 494 494 = true := by decide +kernel
theorem part_ejf : scan (.fork initial deck) 15 f_ejf 3 594 495 = true := by decide +kernel
theorem part_ejgb : scan (.fork initial deck) 14 f_ejgb 4 1694 4961 = true := by decide +kernel
theorem part_ejgc : scan (.fork initial deck) 14 f_ejgc 4 2694 4962 = true := by decide +kernel
theorem part_ejgg : scan (.fork initial deck) 14 f_ejgg 4 6694 4966 = true := by decide +kernel
theorem part_ejgj : scan (.fork initial deck) 14 f_ejgj 4 9694 4969 = true := by decide +kernel
theorem part_ejgkk : scan (.fork initial deck) 13 f_ejgkk 5 110694 49710 = true := by decide +kernel
theorem part_ejgko : scan (.fork initial deck) 13 f_ejgko 5 150694 49714 = true := by decide +kernel
theorem part_ejgk : scan (.fork initial deck) 14 f_ejgk 4 10694 4970 = true := by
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
    · exact part_ejgkk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejgko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejg : scan (.fork initial deck) 15 f_ejg 3 694 496 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejgb
  · apply takeCell
    · decide +kernel
    · exact part_ejgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejgg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejgj
  · apply takeCell
    · decide +kernel
    · exact part_ejgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejhd : scan (.fork initial deck) 14 f_ejhd 4 3794 4973 = true := by decide +kernel
theorem part_ejhe : scan (.fork initial deck) 14 f_ejhe 4 4794 4974 = true := by decide +kernel
theorem part_ejhf : scan (.fork initial deck) 14 f_ejhf 4 5794 4975 = true := by decide +kernel
theorem part_ejhg : scan (.fork initial deck) 14 f_ejhg 4 6794 4976 = true := by decide +kernel
theorem part_ejhh : scan (.fork initial deck) 14 f_ejhh 4 7794 4977 = true := by decide +kernel
theorem part_ejhih : scan (.fork initial deck) 13 f_ejhih 5 78794 49787 = true := by decide +kernel
theorem part_ejhii : scan (.fork initial deck) 13 f_ejhii 5 88794 49788 = true := by decide +kernel
theorem part_ejhil : scan (.fork initial deck) 13 f_ejhil 5 118794 49791 = true := by decide +kernel
theorem part_ejhi : scan (.fork initial deck) 14 f_ejhi 4 8794 4978 = true := by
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
    · exact part_ejhih
  · apply takeCell
    · decide +kernel
    · exact part_ejhii
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejhil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejhj : scan (.fork initial deck) 14 f_ejhj 4 9794 4979 = true := by decide +kernel
theorem part_ejh : scan (.fork initial deck) 15 f_ejh 3 794 497 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejhd
  · apply takeCell
    · decide +kernel
    · exact part_ejhe
  · apply takeCell
    · decide +kernel
    · exact part_ejhf
  · apply takeCell
    · decide +kernel
    · exact part_ejhg
  · apply takeCell
    · decide +kernel
    · exact part_ejhh
  · apply takeCell
    · decide +kernel
    · exact part_ejhi
  · apply takeCell
    · decide +kernel
    · exact part_ejhj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eji : scan (.fork initial deck) 15 f_eji 3 894 498 = true := by decide +kernel
theorem part_ejjj : scan (.fork initial deck) 14 f_ejjj 4 9994 4999 = true := by decide +kernel
theorem part_ejjk : scan (.fork initial deck) 14 f_ejjk 4 10994 5000 = true := by decide +kernel
theorem part_ejjo : scan (.fork initial deck) 14 f_ejjo 4 14994 5004 = true := by decide +kernel
theorem part_ejjp : scan (.fork initial deck) 14 f_ejjp 4 15994 5005 = true := by decide +kernel
theorem part_ejjr : scan (.fork initial deck) 14 f_ejjr 4 17994 5007 = true := by decide +kernel
theorem part_ejjs : scan (.fork initial deck) 14 f_ejjs 4 18994 5008 = true := by decide +kernel
theorem part_ejj : scan (.fork initial deck) 15 f_ejj 3 994 499 = true := by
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
    · exact part_ejjj
  · apply takeCell
    · decide +kernel
    · exact part_ejjk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejjo
  · apply takeCell
    · decide +kernel
    · exact part_ejjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejjr
  · apply takeCell
    · decide +kernel
    · exact part_ejjs

theorem part_ejkd : scan (.fork initial deck) 14 f_ejkd 4 4094 5003 = true := by decide +kernel
theorem part_ejkj : scan (.fork initial deck) 14 f_ejkj 4 10094 5009 = true := by decide +kernel
theorem part_ejkk : scan (.fork initial deck) 14 f_ejkk 4 11094 5010 = true := by decide +kernel
theorem part_ejkl : scan (.fork initial deck) 14 f_ejkl 4 12094 5011 = true := by decide +kernel
theorem part_ejkn : scan (.fork initial deck) 14 f_ejkn 4 14094 5013 = true := by decide +kernel
theorem part_ejk : scan (.fork initial deck) 15 f_ejk 3 1094 500 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejkd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejkj
  · apply takeCell
    · decide +kernel
    · exact part_ejkk
  · apply takeCell
    · decide +kernel
    · exact part_ejkl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejkn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejla : scan (.fork initial deck) 14 f_ejla 4 1194 5010 = true := by decide +kernel
theorem part_ejld : scan (.fork initial deck) 14 f_ejld 4 4194 5013 = true := by decide +kernel
theorem part_ejle : scan (.fork initial deck) 14 f_ejle 4 5194 5014 = true := by decide +kernel
theorem part_ejlj : scan (.fork initial deck) 14 f_ejlj 4 10194 5019 = true := by decide +kernel
theorem part_ejlk : scan (.fork initial deck) 14 f_ejlk 4 11194 5020 = true := by decide +kernel
theorem part_ejll : scan (.fork initial deck) 14 f_ejll 4 12194 5021 = true := by decide +kernel
theorem part_ejlm : scan (.fork initial deck) 14 f_ejlm 4 13194 5022 = true := by decide +kernel
theorem part_ejln : scan (.fork initial deck) 14 f_ejln 4 14194 5023 = true := by decide +kernel
theorem part_ejlo : scan (.fork initial deck) 14 f_ejlo 4 15194 5024 = true := by decide +kernel
theorem part_ejl : scan (.fork initial deck) 15 f_ejl 3 1194 501 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ejla
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejld
  · apply takeCell
    · decide +kernel
    · exact part_ejle
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejlj
  · apply takeCell
    · decide +kernel
    · exact part_ejlk
  · apply takeCell
    · decide +kernel
    · exact part_ejll
  · apply takeCell
    · decide +kernel
    · exact part_ejlm
  · apply takeCell
    · decide +kernel
    · exact part_ejln
  · apply takeCell
    · decide +kernel
    · exact part_ejlo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejmj : scan (.fork initial deck) 14 f_ejmj 4 10294 5029 = true := by decide +kernel
theorem part_ejmk : scan (.fork initial deck) 14 f_ejmk 4 11294 5030 = true := by decide +kernel
theorem part_ejml : scan (.fork initial deck) 14 f_ejml 4 12294 5031 = true := by decide +kernel
theorem part_ejmm : scan (.fork initial deck) 14 f_ejmm 4 13294 5032 = true := by decide +kernel
theorem part_ejm : scan (.fork initial deck) 15 f_ejm 3 1294 502 = true := by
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
    · exact part_ejmj
  · apply takeCell
    · decide +kernel
    · exact part_ejmk
  · apply takeCell
    · decide +kernel
    · exact part_ejml
  · apply takeCell
    · decide +kernel
    · exact part_ejmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejnj : scan (.fork initial deck) 14 f_ejnj 4 10394 5039 = true := by decide +kernel
theorem part_ejnk : scan (.fork initial deck) 14 f_ejnk 4 11394 5040 = true := by decide +kernel
theorem part_ejnn : scan (.fork initial deck) 14 f_ejnn 4 14394 5043 = true := by decide +kernel
theorem part_ejno : scan (.fork initial deck) 14 f_ejno 4 15394 5044 = true := by decide +kernel
theorem part_ejnr : scan (.fork initial deck) 14 f_ejnr 4 18394 5047 = true := by decide +kernel
theorem part_ejn : scan (.fork initial deck) 15 f_ejn 3 1394 503 = true := by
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
    · exact part_ejnj
  · apply takeCell
    · decide +kernel
    · exact part_ejnk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejnn
  · apply takeCell
    · decide +kernel
    · exact part_ejno
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejnr
  · decide +kernel

theorem part_ejoc : scan (.fork initial deck) 14 f_ejoc 4 3494 5042 = true := by decide +kernel
theorem part_ejoj : scan (.fork initial deck) 14 f_ejoj 4 10494 5049 = true := by decide +kernel
theorem part_ejok : scan (.fork initial deck) 14 f_ejok 4 11494 5050 = true := by decide +kernel
theorem part_ejoo : scan (.fork initial deck) 14 f_ejoo 4 15494 5054 = true := by decide +kernel
theorem part_ejop : scan (.fork initial deck) 14 f_ejop 4 16494 5055 = true := by decide +kernel
theorem part_ejor : scan (.fork initial deck) 14 f_ejor 4 18494 5057 = true := by decide +kernel
theorem part_ejos : scan (.fork initial deck) 14 f_ejos 4 19494 5058 = true := by decide +kernel
theorem part_ejo : scan (.fork initial deck) 15 f_ejo 3 1494 504 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejoc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejoj
  · apply takeCell
    · decide +kernel
    · exact part_ejok
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejoo
  · apply takeCell
    · decide +kernel
    · exact part_ejop
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejor
  · apply takeCell
    · decide +kernel
    · exact part_ejos

theorem part_ejpd : scan (.fork initial deck) 14 f_ejpd 4 4594 5053 = true := by decide +kernel
theorem part_ejpe : scan (.fork initial deck) 14 f_ejpe 4 5594 5054 = true := by decide +kernel
theorem part_ejpf : scan (.fork initial deck) 14 f_ejpf 4 6594 5055 = true := by decide +kernel
theorem part_ejph : scan (.fork initial deck) 14 f_ejph 4 8594 5057 = true := by decide +kernel
theorem part_ejpi : scan (.fork initial deck) 14 f_ejpi 4 9594 5058 = true := by decide +kernel
theorem part_ejpj : scan (.fork initial deck) 14 f_ejpj 4 10594 5059 = true := by decide +kernel
theorem part_ejp : scan (.fork initial deck) 15 f_ejp 3 1594 505 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejpd
  · apply takeCell
    · decide +kernel
    · exact part_ejpe
  · apply takeCell
    · decide +kernel
    · exact part_ejpf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejph
  · apply takeCell
    · decide +kernel
    · exact part_ejpi
  · apply takeCell
    · decide +kernel
    · exact part_ejpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ejr : scan (.fork initial deck) 15 f_ejr 3 1794 507 = true := by decide +kernel
theorem part_ej : scan (.fork initial deck) 16 f_ej 2 94 49 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eja
  · apply takeCell
    · decide +kernel
    · exact part_ejb
  · apply takeCell
    · decide +kernel
    · exact part_ejc
  · apply takeCell
    · decide +kernel
    · exact part_ejd
  · apply takeCell
    · decide +kernel
    · exact part_eje
  · apply takeCell
    · decide +kernel
    · exact part_ejf
  · apply takeCell
    · decide +kernel
    · exact part_ejg
  · apply takeCell
    · decide +kernel
    · exact part_ejh
  · apply takeCell
    · decide +kernel
    · exact part_eji
  · apply takeCell
    · decide +kernel
    · exact part_ejj
  · apply takeCell
    · decide +kernel
    · exact part_ejk
  · apply takeCell
    · decide +kernel
    · exact part_ejl
  · apply takeCell
    · decide +kernel
    · exact part_ejm
  · apply takeCell
    · decide +kernel
    · exact part_ejn
  · apply takeCell
    · decide +kernel
    · exact part_ejo
  · apply takeCell
    · decide +kernel
    · exact part_ejp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ejr
  · decide +kernel

theorem part_eka : scan (.fork initial deck) 15 f_eka 3 104 500 = true := by decide +kernel
theorem part_ekca : scan (.fork initial deck) 14 f_ekca 4 304 5020 = true := by decide +kernel
theorem part_ekcc : scan (.fork initial deck) 14 f_ekcc 4 2304 5022 = true := by decide +kernel
theorem part_ekce : scan (.fork initial deck) 14 f_ekce 4 4304 5024 = true := by decide +kernel
theorem part_ekcg : scan (.fork initial deck) 14 f_ekcg 4 6304 5026 = true := by decide +kernel
theorem part_ekck : scan (.fork initial deck) 14 f_ekck 4 10304 5030 = true := by decide +kernel
theorem part_ekcl : scan (.fork initial deck) 14 f_ekcl 4 11304 5031 = true := by decide +kernel
theorem part_ekcm : scan (.fork initial deck) 14 f_ekcm 4 12304 5032 = true := by decide +kernel
theorem part_ekcq : scan (.fork initial deck) 14 f_ekcq 4 16304 5036 = true := by decide +kernel
theorem part_ekc : scan (.fork initial deck) 15 f_ekc 3 304 502 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ekca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekck
  · apply takeCell
    · decide +kernel
    · exact part_ekcl
  · apply takeCell
    · decide +kernel
    · exact part_ekcm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekcq
  · decide +kernel
  · decide +kernel

theorem part_ekd : scan (.fork initial deck) 15 f_ekd 3 404 503 = true := by decide +kernel
theorem part_eke : scan (.fork initial deck) 15 f_eke 3 504 504 = true := by decide +kernel
theorem part_ekgb : scan (.fork initial deck) 14 f_ekgb 4 1704 5061 = true := by decide +kernel
theorem part_ekgj : scan (.fork initial deck) 14 f_ekgj 4 9704 5069 = true := by decide +kernel
theorem part_ekgk : scan (.fork initial deck) 14 f_ekgk 4 10704 5070 = true := by decide +kernel
theorem part_ekgm : scan (.fork initial deck) 14 f_ekgm 4 12704 5072 = true := by decide +kernel
theorem part_ekg : scan (.fork initial deck) 15 f_ekg 3 704 506 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekgb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekgj
  · apply takeCell
    · decide +kernel
    · exact part_ekgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ekh : scan (.fork initial deck) 15 f_ekh 3 804 507 = true := by decide +kernel
theorem part_eki : scan (.fork initial deck) 15 f_eki 3 904 508 = true := by decide +kernel
theorem part_ekj : scan (.fork initial deck) 15 f_ekj 3 1004 509 = true := by decide +kernel
theorem part_ekkd : scan (.fork initial deck) 14 f_ekkd 4 4104 5103 = true := by decide +kernel
theorem part_ekke : scan (.fork initial deck) 14 f_ekke 4 5104 5104 = true := by decide +kernel
theorem part_ekkf : scan (.fork initial deck) 14 f_ekkf 4 6104 5105 = true := by decide +kernel
theorem part_ekki : scan (.fork initial deck) 14 f_ekki 4 9104 5108 = true := by decide +kernel
theorem part_ekkm : scan (.fork initial deck) 14 f_ekkm 4 13104 5112 = true := by decide +kernel
theorem part_ekkn : scan (.fork initial deck) 14 f_ekkn 4 14104 5113 = true := by decide +kernel
theorem part_ekko : scan (.fork initial deck) 14 f_ekko 4 15104 5114 = true := by decide +kernel
theorem part_ekkq : scan (.fork initial deck) 14 f_ekkq 4 17104 5116 = true := by decide +kernel
theorem part_ekk : scan (.fork initial deck) 15 f_ekk 3 1104 510 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekkd
  · apply takeCell
    · decide +kernel
    · exact part_ekke
  · apply takeCell
    · decide +kernel
    · exact part_ekkf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekki
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekkm
  · apply takeCell
    · decide +kernel
    · exact part_ekkn
  · apply takeCell
    · decide +kernel
    · exact part_ekko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekkq
  · decide +kernel
  · decide +kernel

theorem part_ekmf : scan (.fork initial deck) 14 f_ekmf 4 6304 5125 = true := by decide +kernel
theorem part_ekmg : scan (.fork initial deck) 14 f_ekmg 4 7304 5126 = true := by decide +kernel
theorem part_ekmi : scan (.fork initial deck) 14 f_ekmi 4 9304 5128 = true := by decide +kernel
theorem part_ekmk : scan (.fork initial deck) 14 f_ekmk 4 11304 5130 = true := by decide +kernel
theorem part_ekmm : scan (.fork initial deck) 14 f_ekmm 4 13304 5132 = true := by decide +kernel
theorem part_ekmn : scan (.fork initial deck) 14 f_ekmn 4 14304 5133 = true := by decide +kernel
theorem part_ekm : scan (.fork initial deck) 15 f_ekm 3 1304 512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekmf
  · apply takeCell
    · decide +kernel
    · exact part_ekmg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekmi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekmm
  · apply takeCell
    · decide +kernel
    · exact part_ekmn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ekn : scan (.fork initial deck) 15 f_ekn 3 1404 513 = true := by decide +kernel
theorem part_ekoj : scan (.fork initial deck) 14 f_ekoj 4 10504 5149 = true := by decide +kernel
theorem part_ekol : scan (.fork initial deck) 14 f_ekol 4 12504 5151 = true := by decide +kernel
theorem part_ekom : scan (.fork initial deck) 14 f_ekom 4 13504 5152 = true := by decide +kernel
theorem part_ekon : scan (.fork initial deck) 14 f_ekon 4 14504 5153 = true := by decide +kernel
theorem part_ekoo : scan (.fork initial deck) 14 f_ekoo 4 15504 5154 = true := by decide +kernel
theorem part_ekop : scan (.fork initial deck) 14 f_ekop 4 16504 5155 = true := by decide +kernel
theorem part_ekoq : scan (.fork initial deck) 14 f_ekoq 4 17504 5156 = true := by decide +kernel
theorem part_ekor : scan (.fork initial deck) 14 f_ekor 4 18504 5157 = true := by decide +kernel
theorem part_ekos : scan (.fork initial deck) 14 f_ekos 4 19504 5158 = true := by decide +kernel
theorem part_eko : scan (.fork initial deck) 15 f_eko 3 1504 514 = true := by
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
    · exact part_ekoj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekol
  · apply takeCell
    · decide +kernel
    · exact part_ekom
  · apply takeCell
    · decide +kernel
    · exact part_ekon
  · apply takeCell
    · decide +kernel
    · exact part_ekoo
  · apply takeCell
    · decide +kernel
    · exact part_ekop
  · apply takeCell
    · decide +kernel
    · exact part_ekoq
  · apply takeCell
    · decide +kernel
    · exact part_ekor
  · apply takeCell
    · decide +kernel
    · exact part_ekos

theorem part_ekpj : scan (.fork initial deck) 14 f_ekpj 4 10604 5159 = true := by decide +kernel
theorem part_ekpk : scan (.fork initial deck) 14 f_ekpk 4 11604 5160 = true := by decide +kernel
theorem part_ekpl : scan (.fork initial deck) 14 f_ekpl 4 12604 5161 = true := by decide +kernel
theorem part_ekpo : scan (.fork initial deck) 14 f_ekpo 4 15604 5164 = true := by decide +kernel
theorem part_ekpp : scan (.fork initial deck) 14 f_ekpp 4 16604 5165 = true := by decide +kernel
theorem part_ekpqk : scan (.fork initial deck) 13 f_ekpqk 5 117604 51670 = true := by decide +kernel
theorem part_ekpql : scan (.fork initial deck) 13 f_ekpql 5 127604 51671 = true := by decide +kernel
theorem part_ekpqn : scan (.fork initial deck) 13 f_ekpqn 5 147604 51673 = true := by decide +kernel
theorem part_ekpqp : scan (.fork initial deck) 13 f_ekpqp 5 167604 51675 = true := by decide +kernel
theorem part_ekpq : scan (.fork initial deck) 14 f_ekpq 4 17604 5166 = true := by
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
    · exact part_ekpqk
  · apply takeCell
    · decide +kernel
    · exact part_ekpql
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekpqn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekpqp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ekpr : scan (.fork initial deck) 14 f_ekpr 4 18604 5167 = true := by decide +kernel
theorem part_ekps : scan (.fork initial deck) 14 f_ekps 4 19604 5168 = true := by decide +kernel
theorem part_ekp : scan (.fork initial deck) 15 f_ekp 3 1604 515 = true := by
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
    · exact part_ekpj
  · apply takeCell
    · decide +kernel
    · exact part_ekpk
  · apply takeCell
    · decide +kernel
    · exact part_ekpl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekpo
  · apply takeCell
    · decide +kernel
    · exact part_ekpp
  · apply takeCell
    · decide +kernel
    · exact part_ekpq
  · apply takeCell
    · decide +kernel
    · exact part_ekpr
  · apply takeCell
    · decide +kernel
    · exact part_ekps

theorem part_ekqa : scan (.fork initial deck) 14 f_ekqa 4 1704 5160 = true := by decide +kernel
theorem part_ekqb : scan (.fork initial deck) 14 f_ekqb 4 2704 5161 = true := by decide +kernel
theorem part_ekqc : scan (.fork initial deck) 14 f_ekqc 4 3704 5162 = true := by decide +kernel
theorem part_ekqf : scan (.fork initial deck) 14 f_ekqf 4 6704 5165 = true := by decide +kernel
theorem part_ekqg : scan (.fork initial deck) 14 f_ekqg 4 7704 5166 = true := by decide +kernel
theorem part_ekqj : scan (.fork initial deck) 14 f_ekqj 4 10704 5169 = true := by decide +kernel
theorem part_ekq : scan (.fork initial deck) 15 f_ekq 3 1704 516 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ekqa
  · apply takeCell
    · decide +kernel
    · exact part_ekqb
  · apply takeCell
    · decide +kernel
    · exact part_ekqc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekqf
  · apply takeCell
    · decide +kernel
    · exact part_ekqg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eksa : scan (.fork initial deck) 14 f_eksa 4 1904 5180 = true := by decide +kernel
theorem part_eksb : scan (.fork initial deck) 14 f_eksb 4 2904 5181 = true := by decide +kernel
theorem part_eksc : scan (.fork initial deck) 14 f_eksc 4 3904 5182 = true := by decide +kernel
theorem part_eksf : scan (.fork initial deck) 14 f_eksf 4 6904 5185 = true := by decide +kernel
theorem part_eksg : scan (.fork initial deck) 14 f_eksg 4 7904 5186 = true := by decide +kernel
theorem part_eksj : scan (.fork initial deck) 14 f_eksj 4 10904 5189 = true := by decide +kernel
theorem part_ekso : scan (.fork initial deck) 14 f_ekso 4 15904 5194 = true := by decide +kernel
theorem part_ekss : scan (.fork initial deck) 14 f_ekss 4 19904 5198 = true := by decide +kernel
theorem part_eks : scan (.fork initial deck) 15 f_eks 3 1904 518 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eksa
  · apply takeCell
    · decide +kernel
    · exact part_eksb
  · apply takeCell
    · decide +kernel
    · exact part_eksc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eksf
  · apply takeCell
    · decide +kernel
    · exact part_eksg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eksj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekss

theorem part_ek : scan (.fork initial deck) 16 f_ek 2 104 50 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekc
  · apply takeCell
    · decide +kernel
    · exact part_ekd
  · apply takeCell
    · decide +kernel
    · exact part_eke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekg
  · apply takeCell
    · decide +kernel
    · exact part_ekh
  · apply takeCell
    · decide +kernel
    · exact part_eki
  · apply takeCell
    · decide +kernel
    · exact part_ekj
  · apply takeCell
    · decide +kernel
    · exact part_ekk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ekm
  · apply takeCell
    · decide +kernel
    · exact part_ekn
  · apply takeCell
    · decide +kernel
    · exact part_eko
  · apply takeCell
    · decide +kernel
    · exact part_ekp
  · apply takeCell
    · decide +kernel
    · exact part_ekq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eks

theorem part_elb : scan (.fork initial deck) 15 f_elb 3 214 511 = true := by decide +kernel
theorem part_eld : scan (.fork initial deck) 15 f_eld 3 414 513 = true := by decide +kernel
theorem part_elg : scan (.fork initial deck) 15 f_elg 3 714 516 = true := by decide +kernel
theorem part_elha : scan (.fork initial deck) 14 f_elha 4 814 5170 = true := by decide +kernel
theorem part_elhc : scan (.fork initial deck) 14 f_elhc 4 2814 5172 = true := by decide +kernel
theorem part_elhd : scan (.fork initial deck) 14 f_elhd 4 3814 5173 = true := by decide +kernel
theorem part_elhe : scan (.fork initial deck) 14 f_elhe 4 4814 5174 = true := by decide +kernel
theorem part_elhf : scan (.fork initial deck) 14 f_elhf 4 5814 5175 = true := by decide +kernel
theorem part_elh : scan (.fork initial deck) 15 f_elh 3 814 517 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_elha
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elhc
  · apply takeCell
    · decide +kernel
    · exact part_elhd
  · apply takeCell
    · decide +kernel
    · exact part_elhe
  · apply takeCell
    · decide +kernel
    · exact part_elhf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eli : scan (.fork initial deck) 15 f_eli 3 914 518 = true := by decide +kernel
theorem part_eljb : scan (.fork initial deck) 14 f_eljb 4 2014 5191 = true := by decide +kernel
theorem part_eljd : scan (.fork initial deck) 14 f_eljd 4 4014 5193 = true := by decide +kernel
theorem part_eljf : scan (.fork initial deck) 14 f_eljf 4 6014 5195 = true := by decide +kernel
theorem part_eljg : scan (.fork initial deck) 14 f_eljg 4 7014 5196 = true := by decide +kernel
theorem part_eljh : scan (.fork initial deck) 14 f_eljh 4 8014 5197 = true := by decide +kernel
theorem part_eljj : scan (.fork initial deck) 14 f_eljj 4 10014 5199 = true := by decide +kernel
theorem part_eljk : scan (.fork initial deck) 14 f_eljk 4 11014 5200 = true := by decide +kernel
theorem part_eljl : scan (.fork initial deck) 14 f_eljl 4 12014 5201 = true := by decide +kernel
theorem part_eljm : scan (.fork initial deck) 14 f_eljm 4 13014 5202 = true := by decide +kernel
theorem part_elj : scan (.fork initial deck) 15 f_elj 3 1014 519 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eljb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eljd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eljf
  · apply takeCell
    · decide +kernel
    · exact part_eljg
  · apply takeCell
    · decide +kernel
    · exact part_eljh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eljj
  · apply takeCell
    · decide +kernel
    · exact part_eljk
  · apply takeCell
    · decide +kernel
    · exact part_eljl
  · apply takeCell
    · decide +kernel
    · exact part_eljm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_elkc : scan (.fork initial deck) 14 f_elkc 4 3114 5202 = true := by decide +kernel
theorem part_elkd : scan (.fork initial deck) 14 f_elkd 4 4114 5203 = true := by decide +kernel
theorem part_elkj : scan (.fork initial deck) 14 f_elkj 4 10114 5209 = true := by decide +kernel
theorem part_elkl : scan (.fork initial deck) 14 f_elkl 4 12114 5211 = true := by decide +kernel
theorem part_elkm : scan (.fork initial deck) 14 f_elkm 4 13114 5212 = true := by decide +kernel
theorem part_elkn : scan (.fork initial deck) 14 f_elkn 4 14114 5213 = true := by decide +kernel
theorem part_elk : scan (.fork initial deck) 15 f_elk 3 1114 520 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elkc
  · apply takeCell
    · decide +kernel
    · exact part_elkd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elkj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elkl
  · apply takeCell
    · decide +kernel
    · exact part_elkm
  · apply takeCell
    · decide +kernel
    · exact part_elkn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_elld : scan (.fork initial deck) 14 f_elld 4 4214 5213 = true := by decide +kernel
theorem part_elle : scan (.fork initial deck) 14 f_elle 4 5214 5214 = true := by decide +kernel
theorem part_ellf : scan (.fork initial deck) 14 f_ellf 4 6214 5215 = true := by decide +kernel
theorem part_ellg : scan (.fork initial deck) 14 f_ellg 4 7214 5216 = true := by decide +kernel
theorem part_ellh : scan (.fork initial deck) 14 f_ellh 4 8214 5217 = true := by decide +kernel
theorem part_elli : scan (.fork initial deck) 14 f_elli 4 9214 5218 = true := by decide +kernel
theorem part_ellj : scan (.fork initial deck) 14 f_ellj 4 10214 5219 = true := by decide +kernel
theorem part_elll : scan (.fork initial deck) 14 f_elll 4 12214 5221 = true := by decide +kernel
theorem part_ellm : scan (.fork initial deck) 14 f_ellm 4 13214 5222 = true := by decide +kernel
theorem part_elln : scan (.fork initial deck) 14 f_elln 4 14214 5223 = true := by decide +kernel
theorem part_ello : scan (.fork initial deck) 14 f_ello 4 15214 5224 = true := by decide +kernel
theorem part_ell : scan (.fork initial deck) 15 f_ell 3 1214 521 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elld
  · apply takeCell
    · decide +kernel
    · exact part_elle
  · apply takeCell
    · decide +kernel
    · exact part_ellf
  · apply takeCell
    · decide +kernel
    · exact part_ellg
  · apply takeCell
    · decide +kernel
    · exact part_ellh
  · apply takeCell
    · decide +kernel
    · exact part_elli
  · apply takeCell
    · decide +kernel
    · exact part_ellj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elll
  · apply takeCell
    · decide +kernel
    · exact part_ellm
  · apply takeCell
    · decide +kernel
    · exact part_elln
  · apply takeCell
    · decide +kernel
    · exact part_ello
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_elmf : scan (.fork initial deck) 14 f_elmf 4 6314 5225 = true := by decide +kernel
theorem part_elmg : scan (.fork initial deck) 14 f_elmg 4 7314 5226 = true := by decide +kernel
theorem part_elmj : scan (.fork initial deck) 14 f_elmj 4 10314 5229 = true := by decide +kernel
theorem part_elmm : scan (.fork initial deck) 14 f_elmm 4 13314 5232 = true := by decide +kernel
theorem part_elmn : scan (.fork initial deck) 14 f_elmn 4 14314 5233 = true := by decide +kernel
theorem part_elm : scan (.fork initial deck) 15 f_elm 3 1314 522 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elmf
  · apply takeCell
    · decide +kernel
    · exact part_elmg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elmj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elmm
  · apply takeCell
    · decide +kernel
    · exact part_elmn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_elng : scan (.fork initial deck) 14 f_elng 4 7414 5236 = true := by decide +kernel
theorem part_elnh : scan (.fork initial deck) 14 f_elnh 4 8414 5237 = true := by decide +kernel
theorem part_elni : scan (.fork initial deck) 14 f_elni 4 9414 5238 = true := by decide +kernel
theorem part_elnk : scan (.fork initial deck) 14 f_elnk 4 11414 5240 = true := by decide +kernel
theorem part_elnn : scan (.fork initial deck) 14 f_elnn 4 14414 5243 = true := by decide +kernel
theorem part_eln : scan (.fork initial deck) 15 f_eln 3 1414 523 = true := by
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
    · exact part_elng
  · apply takeCell
    · decide +kernel
    · exact part_elnh
  · apply takeCell
    · decide +kernel
    · exact part_elni
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elnk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_elp : scan (.fork initial deck) 15 f_elp 3 1614 525 = true := by decide +kernel
theorem part_elq : scan (.fork initial deck) 15 f_elq 3 1714 526 = true := by decide +kernel
theorem part_el : scan (.fork initial deck) 16 f_el 2 114 51 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eld
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elg
  · apply takeCell
    · decide +kernel
    · exact part_elh
  · apply takeCell
    · decide +kernel
    · exact part_eli
  · apply takeCell
    · decide +kernel
    · exact part_elj
  · apply takeCell
    · decide +kernel
    · exact part_elk
  · apply takeCell
    · decide +kernel
    · exact part_ell
  · apply takeCell
    · decide +kernel
    · exact part_elm
  · apply takeCell
    · decide +kernel
    · exact part_eln
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_elp
  · apply takeCell
    · decide +kernel
    · exact part_elq
  · decide +kernel
  · decide +kernel

theorem part_ema : scan (.fork initial deck) 15 f_ema 3 124 520 = true := by decide +kernel
theorem part_emc : scan (.fork initial deck) 15 f_emc 3 324 522 = true := by decide +kernel
theorem part_eme : scan (.fork initial deck) 15 f_eme 3 524 524 = true := by decide +kernel
theorem part_emg : scan (.fork initial deck) 15 f_emg 3 724 526 = true := by decide +kernel
theorem part_emh : scan (.fork initial deck) 15 f_emh 3 824 527 = true := by decide +kernel
theorem part_emiaa : scan (.fork initial deck) 13 f_emiaa 5 924 52800 = true := by decide +kernel
theorem part_emiab : scan (.fork initial deck) 13 f_emiab 5 10924 52801 = true := by decide +kernel
theorem part_emiam : scan (.fork initial deck) 13 f_emiam 5 120924 52812 = true := by decide +kernel
theorem part_emiar : scan (.fork initial deck) 13 f_emiar 5 170924 52817 = true := by decide +kernel
theorem part_emias : scan (.fork initial deck) 13 f_emias 5 180924 52818 = true := by decide +kernel
theorem part_emia : scan (.fork initial deck) 14 f_emia 4 924 5280 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_emiaa
  · apply takeCell
    · decide +kernel
    · exact part_emiab
  · decide +kernel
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
    · exact part_emiam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emiar
  · apply takeCell
    · decide +kernel
    · exact part_emias

theorem part_emib : scan (.fork initial deck) 14 f_emib 4 1924 5281 = true := by decide +kernel
theorem part_emic : scan (.fork initial deck) 14 f_emic 4 2924 5282 = true := by decide +kernel
theorem part_emie : scan (.fork initial deck) 14 f_emie 4 4924 5284 = true := by decide +kernel
theorem part_emif : scan (.fork initial deck) 14 f_emif 4 5924 5285 = true := by decide +kernel
theorem part_emii : scan (.fork initial deck) 14 f_emii 4 8924 5288 = true := by decide +kernel
theorem part_emij : scan (.fork initial deck) 14 f_emij 4 9924 5289 = true := by decide +kernel
theorem part_emim : scan (.fork initial deck) 14 f_emim 4 12924 5292 = true := by decide +kernel
theorem part_emir : scan (.fork initial deck) 14 f_emir 4 17924 5297 = true := by decide +kernel
theorem part_emi : scan (.fork initial deck) 15 f_emi 3 924 528 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_emia
  · apply takeCell
    · decide +kernel
    · exact part_emib
  · apply takeCell
    · decide +kernel
    · exact part_emic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emie
  · apply takeCell
    · decide +kernel
    · exact part_emif
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emii
  · apply takeCell
    · decide +kernel
    · exact part_emij
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emir
  · decide +kernel

theorem part_emjb : scan (.fork initial deck) 14 f_emjb 4 2024 5291 = true := by decide +kernel
theorem part_emjd : scan (.fork initial deck) 14 f_emjd 4 4024 5293 = true := by decide +kernel
theorem part_emjf : scan (.fork initial deck) 14 f_emjf 4 6024 5295 = true := by decide +kernel
theorem part_emjh : scan (.fork initial deck) 14 f_emjh 4 8024 5297 = true := by decide +kernel
theorem part_emjj : scan (.fork initial deck) 14 f_emjj 4 10024 5299 = true := by decide +kernel
theorem part_emjk : scan (.fork initial deck) 14 f_emjk 4 11024 5300 = true := by decide +kernel
theorem part_emjl : scan (.fork initial deck) 14 f_emjl 4 12024 5301 = true := by decide +kernel
theorem part_emjm : scan (.fork initial deck) 14 f_emjm 4 13024 5302 = true := by decide +kernel
theorem part_emjn : scan (.fork initial deck) 14 f_emjn 4 14024 5303 = true := by decide +kernel
theorem part_emjo : scan (.fork initial deck) 14 f_emjo 4 15024 5304 = true := by decide +kernel
theorem part_emj : scan (.fork initial deck) 15 f_emj 3 1024 529 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emjb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emjj
  · apply takeCell
    · decide +kernel
    · exact part_emjk
  · apply takeCell
    · decide +kernel
    · exact part_emjl
  · apply takeCell
    · decide +kernel
    · exact part_emjm
  · apply takeCell
    · decide +kernel
    · exact part_emjn
  · apply takeCell
    · decide +kernel
    · exact part_emjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_emk : scan (.fork initial deck) 15 f_emk 3 1124 530 = true := by decide +kernel
theorem part_eml : scan (.fork initial deck) 15 f_eml 3 1224 531 = true := by decide +kernel
theorem part_emma : scan (.fork initial deck) 14 f_emma 4 1324 5320 = true := by decide +kernel
theorem part_emmc : scan (.fork initial deck) 14 f_emmc 4 3324 5322 = true := by decide +kernel
theorem part_emmd : scan (.fork initial deck) 14 f_emmd 4 4324 5323 = true := by decide +kernel
theorem part_emme : scan (.fork initial deck) 14 f_emme 4 5324 5324 = true := by decide +kernel
theorem part_emmi : scan (.fork initial deck) 14 f_emmi 4 9324 5328 = true := by decide +kernel
theorem part_emmj : scan (.fork initial deck) 14 f_emmj 4 10324 5329 = true := by decide +kernel
theorem part_emmk : scan (.fork initial deck) 14 f_emmk 4 11324 5330 = true := by decide +kernel
theorem part_emmm : scan (.fork initial deck) 14 f_emmm 4 13324 5332 = true := by decide +kernel
theorem part_emmn : scan (.fork initial deck) 14 f_emmn 4 14324 5333 = true := by decide +kernel
theorem part_emmq : scan (.fork initial deck) 14 f_emmq 4 17324 5336 = true := by decide +kernel
theorem part_emms : scan (.fork initial deck) 14 f_emms 4 19324 5338 = true := by decide +kernel
theorem part_emm : scan (.fork initial deck) 15 f_emm 3 1324 532 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_emma
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emmc
  · apply takeCell
    · decide +kernel
    · exact part_emmd
  · apply takeCell
    · decide +kernel
    · exact part_emme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emmi
  · apply takeCell
    · decide +kernel
    · exact part_emmj
  · apply takeCell
    · decide +kernel
    · exact part_emmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emmm
  · apply takeCell
    · decide +kernel
    · exact part_emmn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emms

theorem part_emnb : scan (.fork initial deck) 14 f_emnb 4 2424 5331 = true := by decide +kernel
theorem part_emng : scan (.fork initial deck) 14 f_emng 4 7424 5336 = true := by decide +kernel
theorem part_emnj : scan (.fork initial deck) 14 f_emnj 4 10424 5339 = true := by decide +kernel
theorem part_emnl : scan (.fork initial deck) 14 f_emnl 4 12424 5341 = true := by decide +kernel
theorem part_emno : scan (.fork initial deck) 14 f_emno 4 15424 5344 = true := by decide +kernel
theorem part_emnp : scan (.fork initial deck) 14 f_emnp 4 16424 5345 = true := by decide +kernel
theorem part_emnr : scan (.fork initial deck) 14 f_emnr 4 18424 5347 = true := by decide +kernel
theorem part_emn : scan (.fork initial deck) 15 f_emn 3 1424 533 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emng
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emnj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emnl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emno
  · apply takeCell
    · decide +kernel
    · exact part_emnp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emnr
  · decide +kernel

theorem part_emoa : scan (.fork initial deck) 14 f_emoa 4 1524 5340 = true := by decide +kernel
theorem part_emoca : scan (.fork initial deck) 13 f_emoca 5 3524 53420 = true := by decide +kernel
theorem part_emocc : scan (.fork initial deck) 13 f_emocc 5 23524 53422 = true := by decide +kernel
theorem part_emoce : scan (.fork initial deck) 13 f_emoce 5 43524 53424 = true := by decide +kernel
theorem part_emocg : scan (.fork initial deck) 13 f_emocg 5 63524 53426 = true := by decide +kernel
theorem part_emocl : scan (.fork initial deck) 13 f_emocl 5 113524 53431 = true := by decide +kernel
theorem part_emocm : scan (.fork initial deck) 13 f_emocm 5 123524 53432 = true := by decide +kernel
theorem part_emoc : scan (.fork initial deck) 14 f_emoc 4 3524 5342 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_emoca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emocc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emoce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emocg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emocl
  · apply takeCell
    · decide +kernel
    · exact part_emocm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_emod : scan (.fork initial deck) 14 f_emod 4 4524 5343 = true := by decide +kernel
theorem part_emoe : scan (.fork initial deck) 14 f_emoe 4 5524 5344 = true := by decide +kernel
theorem part_emos : scan (.fork initial deck) 14 f_emos 4 19524 5358 = true := by decide +kernel
theorem part_emo : scan (.fork initial deck) 15 f_emo 3 1524 534 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_emoa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emoc
  · apply takeCell
    · decide +kernel
    · exact part_emod
  · apply takeCell
    · decide +kernel
    · exact part_emoe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_emos

theorem part_empg : scan (.fork initial deck) 14 f_empg 4 7624 5356 = true := by decide +kernel
theorem part_empi : scan (.fork initial deck) 14 f_empi 4 9624 5358 = true := by decide +kernel
theorem part_empj : scan (.fork initial deck) 14 f_empj 4 10624 5359 = true := by decide +kernel
theorem part_empl : scan (.fork initial deck) 14 f_empl 4 12624 5361 = true := by decide +kernel
theorem part_empn : scan (.fork initial deck) 14 f_empn 4 14624 5363 = true := by decide +kernel
theorem part_empo : scan (.fork initial deck) 14 f_empo 4 15624 5364 = true := by decide +kernel
theorem part_emp : scan (.fork initial deck) 15 f_emp 3 1624 535 = true := by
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
    · exact part_empg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_empi
  · apply takeCell
    · decide +kernel
    · exact part_empj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_empl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_empn
  · apply takeCell
    · decide +kernel
    · exact part_empo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_emqi : scan (.fork initial deck) 14 f_emqi 4 9724 5368 = true := by decide +kernel
theorem part_emqj : scan (.fork initial deck) 14 f_emqj 4 10724 5369 = true := by decide +kernel
theorem part_emqn : scan (.fork initial deck) 14 f_emqn 4 14724 5373 = true := by decide +kernel
theorem part_emqo : scan (.fork initial deck) 14 f_emqo 4 15724 5374 = true := by decide +kernel
theorem part_emqp : scan (.fork initial deck) 14 f_emqp 4 16724 5375 = true := by decide +kernel
theorem part_emqq : scan (.fork initial deck) 14 f_emqq 4 17724 5376 = true := by decide +kernel
theorem part_emq : scan (.fork initial deck) 15 f_emq 3 1724 536 = true := by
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
    · exact part_emqi
  · apply takeCell
    · decide +kernel
    · exact part_emqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emqn
  · apply takeCell
    · decide +kernel
    · exact part_emqo
  · apply takeCell
    · decide +kernel
    · exact part_emqp
  · apply takeCell
    · decide +kernel
    · exact part_emqq
  · decide +kernel
  · decide +kernel

theorem part_emra : scan (.fork initial deck) 14 f_emra 4 1824 5370 = true := by decide +kernel
theorem part_emre : scan (.fork initial deck) 14 f_emre 4 5824 5374 = true := by decide +kernel
theorem part_emrf : scan (.fork initial deck) 14 f_emrf 4 6824 5375 = true := by decide +kernel
theorem part_emrjj : scan (.fork initial deck) 13 f_emrjj 5 100824 53799 = true := by decide +kernel
theorem part_emrjo : scan (.fork initial deck) 13 f_emrjo 5 150824 53804 = true := by decide +kernel
theorem part_emrjr : scan (.fork initial deck) 13 f_emrjr 5 180824 53807 = true := by decide +kernel
theorem part_emrjs : scan (.fork initial deck) 13 f_emrjs 5 190824 53808 = true := by decide +kernel
theorem part_emrj : scan (.fork initial deck) 14 f_emrj 4 10824 5379 = true := by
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
    · exact part_emrjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emrjo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emrjr
  · apply takeCell
    · decide +kernel
    · exact part_emrjs

theorem part_emrk : scan (.fork initial deck) 14 f_emrk 4 11824 5380 = true := by decide +kernel
theorem part_emrl : scan (.fork initial deck) 14 f_emrl 4 12824 5381 = true := by decide +kernel
theorem part_emrn : scan (.fork initial deck) 14 f_emrn 4 14824 5383 = true := by decide +kernel
theorem part_emro : scan (.fork initial deck) 14 f_emro 4 15824 5384 = true := by decide +kernel
theorem part_emrr : scan (.fork initial deck) 14 f_emrr 4 18824 5387 = true := by decide +kernel
theorem part_emr : scan (.fork initial deck) 15 f_emr 3 1824 537 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_emra
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emre
  · apply takeCell
    · decide +kernel
    · exact part_emrf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emrj
  · apply takeCell
    · decide +kernel
    · exact part_emrk
  · apply takeCell
    · decide +kernel
    · exact part_emrl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emrn
  · apply takeCell
    · decide +kernel
    · exact part_emro
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emrr
  · decide +kernel

theorem part_emsc : scan (.fork initial deck) 14 f_emsc 4 3924 5382 = true := by decide +kernel
theorem part_emsg : scan (.fork initial deck) 14 f_emsg 4 7924 5386 = true := by decide +kernel
theorem part_emsh : scan (.fork initial deck) 14 f_emsh 4 8924 5387 = true := by decide +kernel
theorem part_emss : scan (.fork initial deck) 14 f_emss 4 19924 5398 = true := by decide +kernel
theorem part_ems : scan (.fork initial deck) 15 f_ems 3 1924 538 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emsc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emsg
  · apply takeCell
    · decide +kernel
    · exact part_emsh
  · decide +kernel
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
    · exact part_emss

theorem part_em : scan (.fork initial deck) 16 f_em 2 124 52 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ema
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_emg
  · apply takeCell
    · decide +kernel
    · exact part_emh
  · apply takeCell
    · decide +kernel
    · exact part_emi
  · apply takeCell
    · decide +kernel
    · exact part_emj
  · apply takeCell
    · decide +kernel
    · exact part_emk
  · apply takeCell
    · decide +kernel
    · exact part_eml
  · apply takeCell
    · decide +kernel
    · exact part_emm
  · apply takeCell
    · decide +kernel
    · exact part_emn
  · apply takeCell
    · decide +kernel
    · exact part_emo
  · apply takeCell
    · decide +kernel
    · exact part_emp
  · apply takeCell
    · decide +kernel
    · exact part_emq
  · apply takeCell
    · decide +kernel
    · exact part_emr
  · apply takeCell
    · decide +kernel
    · exact part_ems

theorem part_enan : scan (.fork initial deck) 14 f_enan 4 13134 5313 = true := by decide +kernel
theorem part_enao : scan (.fork initial deck) 14 f_enao 4 14134 5314 = true := by decide +kernel
theorem part_enar : scan (.fork initial deck) 14 f_enar 4 17134 5317 = true := by decide +kernel
theorem part_enas : scan (.fork initial deck) 14 f_enas 4 18134 5318 = true := by decide +kernel
theorem part_ena : scan (.fork initial deck) 15 f_ena 3 134 530 = true := by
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
    · exact part_enan
  · apply takeCell
    · decide +kernel
    · exact part_enao
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enar
  · apply takeCell
    · decide +kernel
    · exact part_enas

theorem part_enbb : scan (.fork initial deck) 14 f_enbb 4 1234 5311 = true := by decide +kernel
theorem part_enbc : scan (.fork initial deck) 14 f_enbc 4 2234 5312 = true := by decide +kernel
theorem part_enbd : scan (.fork initial deck) 14 f_enbd 4 3234 5313 = true := by decide +kernel
theorem part_enbf : scan (.fork initial deck) 14 f_enbf 4 5234 5315 = true := by decide +kernel
theorem part_enbg : scan (.fork initial deck) 14 f_enbg 4 6234 5316 = true := by decide +kernel
theorem part_enbj : scan (.fork initial deck) 14 f_enbj 4 9234 5319 = true := by decide +kernel
theorem part_enbkg : scan (.fork initial deck) 13 f_enbkg 5 70234 53206 = true := by decide +kernel
theorem part_enbkj : scan (.fork initial deck) 13 f_enbkj 5 100234 53209 = true := by decide +kernel
theorem part_enbkk : scan (.fork initial deck) 13 f_enbkk 5 110234 53210 = true := by decide +kernel
theorem part_enbkl : scan (.fork initial deck) 13 f_enbkl 5 120234 53211 = true := by decide +kernel
theorem part_enbkn : scan (.fork initial deck) 13 f_enbkn 5 140234 53213 = true := by decide +kernel
theorem part_enbko : scan (.fork initial deck) 13 f_enbko 5 150234 53214 = true := by decide +kernel
theorem part_enbks : scan (.fork initial deck) 13 f_enbks 5 190234 53218 = true := by decide +kernel
theorem part_enbk : scan (.fork initial deck) 14 f_enbk 4 10234 5320 = true := by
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
    · exact part_enbkg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbkj
  · apply takeCell
    · decide +kernel
    · exact part_enbkk
  · apply takeCell
    · decide +kernel
    · exact part_enbkl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbkn
  · apply takeCell
    · decide +kernel
    · exact part_enbko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbks

theorem part_enbl : scan (.fork initial deck) 14 f_enbl 4 11234 5321 = true := by decide +kernel
theorem part_enbm : scan (.fork initial deck) 14 f_enbm 4 12234 5322 = true := by decide +kernel
theorem part_enbo : scan (.fork initial deck) 14 f_enbo 4 14234 5324 = true := by decide +kernel
theorem part_enb : scan (.fork initial deck) 15 f_enb 3 234 531 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbb
  · apply takeCell
    · decide +kernel
    · exact part_enbc
  · apply takeCell
    · decide +kernel
    · exact part_enbd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbf
  · apply takeCell
    · decide +kernel
    · exact part_enbg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbj
  · apply takeCell
    · decide +kernel
    · exact part_enbk
  · apply takeCell
    · decide +kernel
    · exact part_enbl
  · apply takeCell
    · decide +kernel
    · exact part_enbm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_encc : scan (.fork initial deck) 14 f_encc 4 2334 5322 = true := by decide +kernel
theorem part_encd : scan (.fork initial deck) 14 f_encd 4 3334 5323 = true := by decide +kernel
theorem part_ench : scan (.fork initial deck) 14 f_ench 4 7334 5327 = true := by decide +kernel
theorem part_encjj : scan (.fork initial deck) 13 f_encjj 5 99334 53299 = true := by decide +kernel
theorem part_encjl : scan (.fork initial deck) 13 f_encjl 5 119334 53301 = true := by decide +kernel
theorem part_encjm : scan (.fork initial deck) 13 f_encjm 5 129334 53302 = true := by decide +kernel
theorem part_encjo : scan (.fork initial deck) 13 f_encjo 5 149334 53304 = true := by decide +kernel
theorem part_encj : scan (.fork initial deck) 14 f_encj 4 9334 5329 = true := by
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
    · exact part_encjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_encjl
  · apply takeCell
    · decide +kernel
    · exact part_encjm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_encjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_enc : scan (.fork initial deck) 15 f_enc 3 334 532 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_encc
  · apply takeCell
    · decide +kernel
    · exact part_encd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ench
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_encj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_end : scan (.fork initial deck) 15 f_end 3 434 533 = true := by decide +kernel
theorem part_ene : scan (.fork initial deck) 15 f_ene 3 534 534 = true := by decide +kernel
theorem part_enfb : scan (.fork initial deck) 14 f_enfb 4 1634 5351 = true := by decide +kernel
theorem part_enfc : scan (.fork initial deck) 14 f_enfc 4 2634 5352 = true := by decide +kernel
theorem part_enff : scan (.fork initial deck) 14 f_enff 4 5634 5355 = true := by decide +kernel
theorem part_enfg : scan (.fork initial deck) 14 f_enfg 4 6634 5356 = true := by decide +kernel
theorem part_enfj : scan (.fork initial deck) 14 f_enfj 4 9634 5359 = true := by decide +kernel
theorem part_enfk : scan (.fork initial deck) 14 f_enfk 4 10634 5360 = true := by decide +kernel
theorem part_enfl : scan (.fork initial deck) 14 f_enfl 4 11634 5361 = true := by decide +kernel
theorem part_enfm : scan (.fork initial deck) 14 f_enfm 4 12634 5362 = true := by decide +kernel
theorem part_enfn : scan (.fork initial deck) 14 f_enfn 4 13634 5363 = true := by decide +kernel
theorem part_enfo : scan (.fork initial deck) 14 f_enfo 4 14634 5364 = true := by decide +kernel
theorem part_enfp : scan (.fork initial deck) 14 f_enfp 4 15634 5365 = true := by decide +kernel
theorem part_enfs : scan (.fork initial deck) 14 f_enfs 4 18634 5368 = true := by decide +kernel
theorem part_enf : scan (.fork initial deck) 15 f_enf 3 634 535 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enfb
  · apply takeCell
    · decide +kernel
    · exact part_enfc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enff
  · apply takeCell
    · decide +kernel
    · exact part_enfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enfj
  · apply takeCell
    · decide +kernel
    · exact part_enfk
  · apply takeCell
    · decide +kernel
    · exact part_enfl
  · apply takeCell
    · decide +kernel
    · exact part_enfm
  · apply takeCell
    · decide +kernel
    · exact part_enfn
  · apply takeCell
    · decide +kernel
    · exact part_enfo
  · apply takeCell
    · decide +kernel
    · exact part_enfp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enfs

theorem part_eng : scan (.fork initial deck) 15 f_eng 3 734 536 = true := by decide +kernel
theorem part_enh : scan (.fork initial deck) 15 f_enh 3 834 537 = true := by decide +kernel
theorem part_eni : scan (.fork initial deck) 15 f_eni 3 934 538 = true := by decide +kernel
theorem part_enjb : scan (.fork initial deck) 14 f_enjb 4 2034 5391 = true := by decide +kernel
theorem part_enjc : scan (.fork initial deck) 14 f_enjc 4 3034 5392 = true := by decide +kernel
theorem part_enjd : scan (.fork initial deck) 14 f_enjd 4 4034 5393 = true := by decide +kernel
theorem part_enjf : scan (.fork initial deck) 14 f_enjf 4 6034 5395 = true := by decide +kernel
theorem part_enjg : scan (.fork initial deck) 14 f_enjg 4 7034 5396 = true := by decide +kernel
theorem part_enjj : scan (.fork initial deck) 14 f_enjj 4 10034 5399 = true := by decide +kernel
theorem part_enjk : scan (.fork initial deck) 14 f_enjk 4 11034 5400 = true := by decide +kernel
theorem part_enjn : scan (.fork initial deck) 14 f_enjn 4 14034 5403 = true := by decide +kernel
theorem part_enjo : scan (.fork initial deck) 14 f_enjo 4 15034 5404 = true := by decide +kernel
theorem part_enjp : scan (.fork initial deck) 14 f_enjp 4 16034 5405 = true := by decide +kernel
theorem part_enjs : scan (.fork initial deck) 14 f_enjs 4 19034 5408 = true := by decide +kernel
theorem part_enj : scan (.fork initial deck) 15 f_enj 3 1034 539 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enjb
  · apply takeCell
    · decide +kernel
    · exact part_enjc
  · apply takeCell
    · decide +kernel
    · exact part_enjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enjf
  · apply takeCell
    · decide +kernel
    · exact part_enjg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enjj
  · apply takeCell
    · decide +kernel
    · exact part_enjk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enjn
  · apply takeCell
    · decide +kernel
    · exact part_enjo
  · apply takeCell
    · decide +kernel
    · exact part_enjp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enjs

theorem part_enkc : scan (.fork initial deck) 14 f_enkc 4 3134 5402 = true := by decide +kernel
theorem part_enkd : scan (.fork initial deck) 14 f_enkd 4 4134 5403 = true := by decide +kernel
theorem part_enkj : scan (.fork initial deck) 14 f_enkj 4 10134 5409 = true := by decide +kernel
theorem part_enkl : scan (.fork initial deck) 14 f_enkl 4 12134 5411 = true := by decide +kernel
theorem part_enkp : scan (.fork initial deck) 14 f_enkp 4 16134 5415 = true := by decide +kernel
theorem part_enkq : scan (.fork initial deck) 14 f_enkq 4 17134 5416 = true := by decide +kernel
theorem part_enk : scan (.fork initial deck) 15 f_enk 3 1134 540 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enkc
  · apply takeCell
    · decide +kernel
    · exact part_enkd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enkj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enkl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enkp
  · apply takeCell
    · decide +kernel
    · exact part_enkq
  · decide +kernel
  · decide +kernel

theorem part_enl : scan (.fork initial deck) 15 f_enl 3 1234 541 = true := by decide +kernel
theorem part_enm : scan (.fork initial deck) 15 f_enm 3 1334 542 = true := by decide +kernel
theorem part_ennf : scan (.fork initial deck) 14 f_ennf 4 6434 5435 = true := by decide +kernel
theorem part_ennj : scan (.fork initial deck) 14 f_ennj 4 10434 5439 = true := by decide +kernel
theorem part_ennk : scan (.fork initial deck) 14 f_ennk 4 11434 5440 = true := by decide +kernel
theorem part_ennn : scan (.fork initial deck) 14 f_ennn 4 14434 5443 = true := by decide +kernel
theorem part_enno : scan (.fork initial deck) 14 f_enno 4 15434 5444 = true := by decide +kernel
theorem part_ennp : scan (.fork initial deck) 14 f_ennp 4 16434 5445 = true := by decide +kernel
theorem part_ennr : scan (.fork initial deck) 14 f_ennr 4 18434 5447 = true := by decide +kernel
theorem part_enns : scan (.fork initial deck) 14 f_enns 4 19434 5448 = true := by decide +kernel
theorem part_enn : scan (.fork initial deck) 15 f_enn 3 1434 543 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ennf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ennj
  · apply takeCell
    · decide +kernel
    · exact part_ennk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ennn
  · apply takeCell
    · decide +kernel
    · exact part_enno
  · apply takeCell
    · decide +kernel
    · exact part_ennp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ennr
  · apply takeCell
    · decide +kernel
    · exact part_enns

theorem part_enoc : scan (.fork initial deck) 14 f_enoc 4 3534 5442 = true := by decide +kernel
theorem part_enod : scan (.fork initial deck) 14 f_enod 4 4534 5443 = true := by decide +kernel
theorem part_enoj : scan (.fork initial deck) 14 f_enoj 4 10534 5449 = true := by decide +kernel
theorem part_enok : scan (.fork initial deck) 14 f_enok 4 11534 5450 = true := by decide +kernel
theorem part_enol : scan (.fork initial deck) 14 f_enol 4 12534 5451 = true := by decide +kernel
theorem part_enop : scan (.fork initial deck) 14 f_enop 4 16534 5455 = true := by decide +kernel
theorem part_eno : scan (.fork initial deck) 15 f_eno 3 1534 544 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enoc
  · apply takeCell
    · decide +kernel
    · exact part_enod
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enoj
  · apply takeCell
    · decide +kernel
    · exact part_enok
  · apply takeCell
    · decide +kernel
    · exact part_enol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enop
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_enp : scan (.fork initial deck) 15 f_enp 3 1634 545 = true := by decide +kernel
theorem part_enr : scan (.fork initial deck) 15 f_enr 3 1834 547 = true := by decide +kernel
theorem part_en : scan (.fork initial deck) 16 f_en 2 134 53 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ena
  · apply takeCell
    · decide +kernel
    · exact part_enb
  · apply takeCell
    · decide +kernel
    · exact part_enc
  · apply takeCell
    · decide +kernel
    · exact part_end
  · apply takeCell
    · decide +kernel
    · exact part_ene
  · apply takeCell
    · decide +kernel
    · exact part_enf
  · apply takeCell
    · decide +kernel
    · exact part_eng
  · apply takeCell
    · decide +kernel
    · exact part_enh
  · apply takeCell
    · decide +kernel
    · exact part_eni
  · apply takeCell
    · decide +kernel
    · exact part_enj
  · apply takeCell
    · decide +kernel
    · exact part_enk
  · apply takeCell
    · decide +kernel
    · exact part_enl
  · apply takeCell
    · decide +kernel
    · exact part_enm
  · apply takeCell
    · decide +kernel
    · exact part_enn
  · apply takeCell
    · decide +kernel
    · exact part_eno
  · apply takeCell
    · decide +kernel
    · exact part_enp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_enr
  · decide +kernel

theorem part_eoa : scan (.fork initial deck) 15 f_eoa 3 144 540 = true := by decide +kernel
theorem part_eob : scan (.fork initial deck) 15 f_eob 3 244 541 = true := by decide +kernel
theorem part_eoc : scan (.fork initial deck) 15 f_eoc 3 344 542 = true := by decide +kernel
theorem part_eoda : scan (.fork initial deck) 14 f_eoda 4 444 5430 = true := by decide +kernel
theorem part_eodb : scan (.fork initial deck) 14 f_eodb 4 1444 5431 = true := by decide +kernel
theorem part_eodi : scan (.fork initial deck) 14 f_eodi 4 8444 5438 = true := by decide +kernel
theorem part_eodk : scan (.fork initial deck) 14 f_eodk 4 10444 5440 = true := by decide +kernel
theorem part_eodm : scan (.fork initial deck) 14 f_eodm 4 12444 5442 = true := by decide +kernel
theorem part_eod : scan (.fork initial deck) 15 f_eod 3 444 543 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eoda
  · apply takeCell
    · decide +kernel
    · exact part_eodb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eodi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eodk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eodm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eoe : scan (.fork initial deck) 15 f_eoe 3 544 544 = true := by decide +kernel
theorem part_eog : scan (.fork initial deck) 15 f_eog 3 744 546 = true := by decide +kernel
theorem part_eoh : scan (.fork initial deck) 15 f_eoh 3 844 547 = true := by decide +kernel
theorem part_eoi : scan (.fork initial deck) 15 f_eoi 3 944 548 = true := by decide +kernel
theorem part_eok : scan (.fork initial deck) 15 f_eok 3 1144 550 = true := by decide +kernel
theorem part_eomc : scan (.fork initial deck) 14 f_eomc 4 3344 5522 = true := by decide +kernel
theorem part_eome : scan (.fork initial deck) 14 f_eome 4 5344 5524 = true := by decide +kernel
theorem part_eomk : scan (.fork initial deck) 14 f_eomk 4 11344 5530 = true := by decide +kernel
theorem part_eoml : scan (.fork initial deck) 14 f_eoml 4 12344 5531 = true := by decide +kernel
theorem part_eomm : scan (.fork initial deck) 14 f_eomm 4 13344 5532 = true := by decide +kernel
theorem part_eomn : scan (.fork initial deck) 14 f_eomn 4 14344 5533 = true := by decide +kernel
theorem part_eom : scan (.fork initial deck) 15 f_eom 3 1344 552 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eomc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eome
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eomk
  · apply takeCell
    · decide +kernel
    · exact part_eoml
  · apply takeCell
    · decide +kernel
    · exact part_eomm
  · apply takeCell
    · decide +kernel
    · exact part_eomn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eon : scan (.fork initial deck) 15 f_eon 3 1444 553 = true := by decide +kernel
theorem part_eood : scan (.fork initial deck) 14 f_eood 4 4544 5543 = true := by decide +kernel
theorem part_eooe : scan (.fork initial deck) 14 f_eooe 4 5544 5544 = true := by decide +kernel
theorem part_eooj : scan (.fork initial deck) 14 f_eooj 4 10544 5549 = true := by decide +kernel
theorem part_eook : scan (.fork initial deck) 14 f_eook 4 11544 5550 = true := by decide +kernel
theorem part_eoor : scan (.fork initial deck) 14 f_eoor 4 18544 5557 = true := by decide +kernel
theorem part_eoo : scan (.fork initial deck) 15 f_eoo 3 1544 554 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eood
  · apply takeCell
    · decide +kernel
    · exact part_eooe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eooj
  · apply takeCell
    · decide +kernel
    · exact part_eook
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoor
  · decide +kernel

theorem part_eoqg : scan (.fork initial deck) 14 f_eoqg 4 7744 5566 = true := by decide +kernel
theorem part_eoqi : scan (.fork initial deck) 14 f_eoqi 4 9744 5568 = true := by decide +kernel
theorem part_eoqk : scan (.fork initial deck) 14 f_eoqk 4 11744 5570 = true := by decide +kernel
theorem part_eoql : scan (.fork initial deck) 14 f_eoql 4 12744 5571 = true := by decide +kernel
theorem part_eoqm : scan (.fork initial deck) 14 f_eoqm 4 13744 5572 = true := by decide +kernel
theorem part_eoqo : scan (.fork initial deck) 14 f_eoqo 4 15744 5574 = true := by decide +kernel
theorem part_eoqq : scan (.fork initial deck) 14 f_eoqq 4 17744 5576 = true := by decide +kernel
theorem part_eoqs : scan (.fork initial deck) 14 f_eoqs 4 19744 5578 = true := by decide +kernel
theorem part_eoq : scan (.fork initial deck) 15 f_eoq 3 1744 556 = true := by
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
    · exact part_eoqg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoqk
  · apply takeCell
    · decide +kernel
    · exact part_eoql
  · apply takeCell
    · decide +kernel
    · exact part_eoqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoqs

theorem part_eor : scan (.fork initial deck) 15 f_eor 3 1844 557 = true := by decide +kernel
theorem part_eosc : scan (.fork initial deck) 14 f_eosc 4 3944 5582 = true := by decide +kernel
theorem part_eosg : scan (.fork initial deck) 14 f_eosg 4 7944 5586 = true := by decide +kernel
theorem part_eosk : scan (.fork initial deck) 14 f_eosk 4 11944 5590 = true := by decide +kernel
theorem part_eoso : scan (.fork initial deck) 14 f_eoso 4 15944 5594 = true := by decide +kernel
theorem part_eoss : scan (.fork initial deck) 14 f_eoss 4 19944 5598 = true := by decide +kernel
theorem part_eos : scan (.fork initial deck) 15 f_eos 3 1944 558 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eosc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eosg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eosk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoss

theorem part_eo : scan (.fork initial deck) 16 f_eo 2 144 54 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eoa
  · apply takeCell
    · decide +kernel
    · exact part_eob
  · apply takeCell
    · decide +kernel
    · exact part_eoc
  · apply takeCell
    · decide +kernel
    · exact part_eod
  · apply takeCell
    · decide +kernel
    · exact part_eoe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eog
  · apply takeCell
    · decide +kernel
    · exact part_eoh
  · apply takeCell
    · decide +kernel
    · exact part_eoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eom
  · apply takeCell
    · decide +kernel
    · exact part_eon
  · apply takeCell
    · decide +kernel
    · exact part_eoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eoq
  · apply takeCell
    · decide +kernel
    · exact part_eor
  · apply takeCell
    · decide +kernel
    · exact part_eos

theorem part_epb : scan (.fork initial deck) 15 f_epb 3 254 551 = true := by decide +kernel
theorem part_epf : scan (.fork initial deck) 15 f_epf 3 654 555 = true := by decide +kernel
theorem part_epg : scan (.fork initial deck) 15 f_epg 3 754 556 = true := by decide +kernel
theorem part_epjb : scan (.fork initial deck) 14 f_epjb 4 2054 5591 = true := by decide +kernel
theorem part_epjc : scan (.fork initial deck) 14 f_epjc 4 3054 5592 = true := by decide +kernel
theorem part_epje : scan (.fork initial deck) 14 f_epje 4 5054 5594 = true := by decide +kernel
theorem part_epjg : scan (.fork initial deck) 14 f_epjg 4 7054 5596 = true := by decide +kernel
theorem part_epjj : scan (.fork initial deck) 14 f_epjj 4 10054 5599 = true := by decide +kernel
theorem part_epj : scan (.fork initial deck) 15 f_epj 3 1054 559 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epjb
  · apply takeCell
    · decide +kernel
    · exact part_epjc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epjg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ep : scan (.fork initial deck) 16 f_ep 2 154 55 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epf
  · apply takeCell
    · decide +kernel
    · exact part_epg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_epj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eqa : scan (.fork initial deck) 15 f_eqa 3 164 560 = true := by decide +kernel
theorem part_eqe : scan (.fork initial deck) 15 f_eqe 3 564 564 = true := by decide +kernel
theorem part_eqi : scan (.fork initial deck) 15 f_eqi 3 964 568 = true := by decide +kernel
theorem part_eqk : scan (.fork initial deck) 15 f_eqk 3 1164 570 = true := by decide +kernel
theorem part_eqma : scan (.fork initial deck) 14 f_eqma 4 1364 5720 = true := by decide +kernel
theorem part_eqme : scan (.fork initial deck) 14 f_eqme 4 5364 5724 = true := by decide +kernel
theorem part_eqmf : scan (.fork initial deck) 14 f_eqmf 4 6364 5725 = true := by decide +kernel
theorem part_eqmm : scan (.fork initial deck) 14 f_eqmm 4 13364 5732 = true := by decide +kernel
theorem part_eqmn : scan (.fork initial deck) 14 f_eqmn 4 14364 5733 = true := by decide +kernel
theorem part_eqmo : scan (.fork initial deck) 14 f_eqmo 4 15364 5734 = true := by decide +kernel
theorem part_eqmq : scan (.fork initial deck) 14 f_eqmq 4 17364 5736 = true := by decide +kernel
theorem part_eqmr : scan (.fork initial deck) 14 f_eqmr 4 18364 5737 = true := by decide +kernel
theorem part_eqms : scan (.fork initial deck) 14 f_eqms 4 19364 5738 = true := by decide +kernel
theorem part_eqm : scan (.fork initial deck) 15 f_eqm 3 1364 572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eqma
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqme
  · apply takeCell
    · decide +kernel
    · exact part_eqmf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqmm
  · apply takeCell
    · decide +kernel
    · exact part_eqmn
  · apply takeCell
    · decide +kernel
    · exact part_eqmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqmq
  · apply takeCell
    · decide +kernel
    · exact part_eqmr
  · apply takeCell
    · decide +kernel
    · exact part_eqms

theorem part_eqnb : scan (.fork initial deck) 14 f_eqnb 4 2464 5731 = true := by decide +kernel
theorem part_eqnf : scan (.fork initial deck) 14 f_eqnf 4 6464 5735 = true := by decide +kernel
theorem part_eqn : scan (.fork initial deck) 15 f_eqn 3 1464 573 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqnf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eqo : scan (.fork initial deck) 15 f_eqo 3 1564 574 = true := by decide +kernel
theorem part_eqqc : scan (.fork initial deck) 14 f_eqqc 4 3764 5762 = true := by decide +kernel
theorem part_eqqd : scan (.fork initial deck) 14 f_eqqd 4 4764 5763 = true := by decide +kernel
theorem part_eqqe : scan (.fork initial deck) 14 f_eqqe 4 5764 5764 = true := by decide +kernel
theorem part_eqqi : scan (.fork initial deck) 14 f_eqqi 4 9764 5768 = true := by decide +kernel
theorem part_eqqj : scan (.fork initial deck) 14 f_eqqj 4 10764 5769 = true := by decide +kernel
theorem part_eqqm : scan (.fork initial deck) 14 f_eqqm 4 13764 5772 = true := by decide +kernel
theorem part_eqqn : scan (.fork initial deck) 14 f_eqqn 4 14764 5773 = true := by decide +kernel
theorem part_eqqo : scan (.fork initial deck) 14 f_eqqo 4 15764 5774 = true := by decide +kernel
theorem part_eqqq : scan (.fork initial deck) 14 f_eqqq 4 17764 5776 = true := by decide +kernel
theorem part_eqqr : scan (.fork initial deck) 14 f_eqqr 4 18764 5777 = true := by decide +kernel
theorem part_eqq : scan (.fork initial deck) 15 f_eqq 3 1764 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqqc
  · apply takeCell
    · decide +kernel
    · exact part_eqqd
  · apply takeCell
    · decide +kernel
    · exact part_eqqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqqi
  · apply takeCell
    · decide +kernel
    · exact part_eqqj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqqm
  · apply takeCell
    · decide +kernel
    · exact part_eqqn
  · apply takeCell
    · decide +kernel
    · exact part_eqqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqqq
  · apply takeCell
    · decide +kernel
    · exact part_eqqr
  · decide +kernel

theorem part_eqrb : scan (.fork initial deck) 14 f_eqrb 4 2864 5771 = true := by decide +kernel
theorem part_eqrf : scan (.fork initial deck) 14 f_eqrf 4 6864 5775 = true := by decide +kernel
theorem part_eqrg : scan (.fork initial deck) 14 f_eqrg 4 7864 5776 = true := by decide +kernel
theorem part_eqrj : scan (.fork initial deck) 14 f_eqrj 4 10864 5779 = true := by decide +kernel
theorem part_eqrn : scan (.fork initial deck) 14 f_eqrn 4 14864 5783 = true := by decide +kernel
theorem part_eqrr : scan (.fork initial deck) 14 f_eqrr 4 18864 5787 = true := by decide +kernel
theorem part_eqr : scan (.fork initial deck) 15 f_eqr 3 1864 577 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqrb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqrf
  · apply takeCell
    · decide +kernel
    · exact part_eqrg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqrn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqrr
  · decide +kernel

theorem part_eqsc : scan (.fork initial deck) 14 f_eqsc 4 3964 5782 = true := by decide +kernel
theorem part_eqse : scan (.fork initial deck) 14 f_eqse 4 5964 5784 = true := by decide +kernel
theorem part_eqsk : scan (.fork initial deck) 14 f_eqsk 4 11964 5790 = true := by decide +kernel
theorem part_eqss : scan (.fork initial deck) 14 f_eqss 4 19964 5798 = true := by decide +kernel
theorem part_eqs : scan (.fork initial deck) 15 f_eqs 3 1964 578 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqsc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqse
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqsk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqss

theorem part_eq : scan (.fork initial deck) 16 f_eq 2 164 56 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_eqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqm
  · apply takeCell
    · decide +kernel
    · exact part_eqn
  · apply takeCell
    · decide +kernel
    · exact part_eqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eqq
  · apply takeCell
    · decide +kernel
    · exact part_eqr
  · apply takeCell
    · decide +kernel
    · exact part_eqs

theorem part_eraj : scan (.fork initial deck) 14 f_eraj 4 9174 5709 = true := by decide +kernel
theorem part_erak : scan (.fork initial deck) 14 f_erak 4 10174 5710 = true := by decide +kernel
theorem part_eran : scan (.fork initial deck) 14 f_eran 4 13174 5713 = true := by decide +kernel
theorem part_erao : scan (.fork initial deck) 14 f_erao 4 14174 5714 = true := by decide +kernel
theorem part_erar : scan (.fork initial deck) 14 f_erar 4 17174 5717 = true := by decide +kernel
theorem part_eras : scan (.fork initial deck) 14 f_eras 4 18174 5718 = true := by decide +kernel
theorem part_era : scan (.fork initial deck) 15 f_era 3 174 570 = true := by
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
    · exact part_eraj
  · apply takeCell
    · decide +kernel
    · exact part_erak
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eran
  · apply takeCell
    · decide +kernel
    · exact part_erao
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erar
  · apply takeCell
    · decide +kernel
    · exact part_eras

theorem part_erbc : scan (.fork initial deck) 14 f_erbc 4 2274 5712 = true := by decide +kernel
theorem part_erbk : scan (.fork initial deck) 14 f_erbk 4 10274 5720 = true := by decide +kernel
theorem part_erbl : scan (.fork initial deck) 14 f_erbl 4 11274 5721 = true := by decide +kernel
theorem part_erbo : scan (.fork initial deck) 14 f_erbo 4 14274 5724 = true := by decide +kernel
theorem part_erbq : scan (.fork initial deck) 14 f_erbq 4 16274 5726 = true := by decide +kernel
theorem part_erbs : scan (.fork initial deck) 14 f_erbs 4 18274 5728 = true := by decide +kernel
theorem part_erb : scan (.fork initial deck) 15 f_erb 3 274 571 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erbc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erbk
  · apply takeCell
    · decide +kernel
    · exact part_erbl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erbo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erbq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erbs

theorem part_erc : scan (.fork initial deck) 15 f_erc 3 374 572 = true := by decide +kernel
theorem part_erej : scan (.fork initial deck) 14 f_erej 4 9574 5749 = true := by decide +kernel
theorem part_erem : scan (.fork initial deck) 14 f_erem 4 12574 5752 = true := by decide +kernel
theorem part_eren : scan (.fork initial deck) 14 f_eren 4 13574 5753 = true := by decide +kernel
theorem part_ereo : scan (.fork initial deck) 14 f_ereo 4 14574 5754 = true := by decide +kernel
theorem part_erer : scan (.fork initial deck) 14 f_erer 4 17574 5757 = true := by decide +kernel
theorem part_eres : scan (.fork initial deck) 14 f_eres 4 18574 5758 = true := by decide +kernel
theorem part_ere : scan (.fork initial deck) 15 f_ere 3 574 574 = true := by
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
    · exact part_erej
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erem
  · apply takeCell
    · decide +kernel
    · exact part_eren
  · apply takeCell
    · decide +kernel
    · exact part_ereo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erer
  · apply takeCell
    · decide +kernel
    · exact part_eres

theorem part_erfb : scan (.fork initial deck) 14 f_erfb 4 1674 5751 = true := by decide +kernel
theorem part_erfc : scan (.fork initial deck) 14 f_erfc 4 2674 5752 = true := by decide +kernel
theorem part_erfd : scan (.fork initial deck) 14 f_erfd 4 3674 5753 = true := by decide +kernel
theorem part_erff : scan (.fork initial deck) 14 f_erff 4 5674 5755 = true := by decide +kernel
theorem part_erfg : scan (.fork initial deck) 14 f_erfg 4 6674 5756 = true := by decide +kernel
theorem part_erfh : scan (.fork initial deck) 14 f_erfh 4 7674 5757 = true := by decide +kernel
theorem part_erfj : scan (.fork initial deck) 14 f_erfj 4 9674 5759 = true := by decide +kernel
theorem part_erfk : scan (.fork initial deck) 14 f_erfk 4 10674 5760 = true := by decide +kernel
theorem part_erfl : scan (.fork initial deck) 14 f_erfl 4 11674 5761 = true := by decide +kernel
theorem part_erfo : scan (.fork initial deck) 14 f_erfo 4 14674 5764 = true := by decide +kernel
theorem part_erfp : scan (.fork initial deck) 14 f_erfp 4 15674 5765 = true := by decide +kernel
theorem part_erfs : scan (.fork initial deck) 14 f_erfs 4 18674 5768 = true := by decide +kernel
theorem part_erf : scan (.fork initial deck) 15 f_erf 3 674 575 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erfb
  · apply takeCell
    · decide +kernel
    · exact part_erfc
  · apply takeCell
    · decide +kernel
    · exact part_erfd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erff
  · apply takeCell
    · decide +kernel
    · exact part_erfg
  · apply takeCell
    · decide +kernel
    · exact part_erfh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erfj
  · apply takeCell
    · decide +kernel
    · exact part_erfk
  · apply takeCell
    · decide +kernel
    · exact part_erfl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erfo
  · apply takeCell
    · decide +kernel
    · exact part_erfp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erfs

theorem part_ergd : scan (.fork initial deck) 14 f_ergd 4 3774 5763 = true := by decide +kernel
theorem part_ergj : scan (.fork initial deck) 14 f_ergj 4 9774 5769 = true := by decide +kernel
theorem part_ergm : scan (.fork initial deck) 14 f_ergm 4 12774 5772 = true := by decide +kernel
theorem part_ergo : scan (.fork initial deck) 14 f_ergo 4 14774 5774 = true := by decide +kernel
theorem part_ergp : scan (.fork initial deck) 14 f_ergp 4 15774 5775 = true := by decide +kernel
theorem part_ergr : scan (.fork initial deck) 14 f_ergr 4 17774 5777 = true := by decide +kernel
theorem part_ergs : scan (.fork initial deck) 14 f_ergs 4 18774 5778 = true := by decide +kernel
theorem part_erg : scan (.fork initial deck) 15 f_erg 3 774 576 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ergd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ergj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ergm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ergo
  · apply takeCell
    · decide +kernel
    · exact part_ergp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ergr
  · apply takeCell
    · decide +kernel
    · exact part_ergs

theorem part_erhb : scan (.fork initial deck) 14 f_erhb 4 1874 5771 = true := by decide +kernel
theorem part_erhk : scan (.fork initial deck) 14 f_erhk 4 10874 5780 = true := by decide +kernel
theorem part_erhm : scan (.fork initial deck) 14 f_erhm 4 12874 5782 = true := by decide +kernel
theorem part_erho : scan (.fork initial deck) 14 f_erho 4 14874 5784 = true := by decide +kernel
theorem part_erh : scan (.fork initial deck) 15 f_erh 3 874 577 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erhb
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
    · exact part_erhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erhm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_eri : scan (.fork initial deck) 15 f_eri 3 974 578 = true := by decide +kernel
theorem part_erjb : scan (.fork initial deck) 14 f_erjb 4 2074 5791 = true := by decide +kernel
theorem part_erjc : scan (.fork initial deck) 14 f_erjc 4 3074 5792 = true := by decide +kernel
theorem part_erjf : scan (.fork initial deck) 14 f_erjf 4 6074 5795 = true := by decide +kernel
theorem part_erjg : scan (.fork initial deck) 14 f_erjg 4 7074 5796 = true := by decide +kernel
theorem part_erjh : scan (.fork initial deck) 14 f_erjh 4 8074 5797 = true := by decide +kernel
theorem part_erjj : scan (.fork initial deck) 14 f_erjj 4 10074 5799 = true := by decide +kernel
theorem part_erjk : scan (.fork initial deck) 14 f_erjk 4 11074 5800 = true := by decide +kernel
theorem part_erjl : scan (.fork initial deck) 14 f_erjl 4 12074 5801 = true := by decide +kernel
theorem part_erjn : scan (.fork initial deck) 14 f_erjn 4 14074 5803 = true := by decide +kernel
theorem part_erjo : scan (.fork initial deck) 14 f_erjo 4 15074 5804 = true := by decide +kernel
theorem part_erjp : scan (.fork initial deck) 14 f_erjp 4 16074 5805 = true := by decide +kernel
theorem part_erjs : scan (.fork initial deck) 14 f_erjs 4 19074 5808 = true := by decide +kernel
theorem part_erj : scan (.fork initial deck) 15 f_erj 3 1074 579 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erjb
  · apply takeCell
    · decide +kernel
    · exact part_erjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erjf
  · apply takeCell
    · decide +kernel
    · exact part_erjg
  · apply takeCell
    · decide +kernel
    · exact part_erjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erjj
  · apply takeCell
    · decide +kernel
    · exact part_erjk
  · apply takeCell
    · decide +kernel
    · exact part_erjl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erjn
  · apply takeCell
    · decide +kernel
    · exact part_erjo
  · apply takeCell
    · decide +kernel
    · exact part_erjp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erjs

theorem part_erkd : scan (.fork initial deck) 14 f_erkd 4 4174 5803 = true := by decide +kernel
theorem part_erke : scan (.fork initial deck) 14 f_erke 4 5174 5804 = true := by decide +kernel
theorem part_erkj : scan (.fork initial deck) 14 f_erkj 4 10174 5809 = true := by decide +kernel
theorem part_erko : scan (.fork initial deck) 14 f_erko 4 15174 5814 = true := by decide +kernel
theorem part_erkp : scan (.fork initial deck) 14 f_erkp 4 16174 5815 = true := by decide +kernel
theorem part_erkq : scan (.fork initial deck) 14 f_erkq 4 17174 5816 = true := by decide +kernel
theorem part_erk : scan (.fork initial deck) 15 f_erk 3 1174 580 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erkd
  · apply takeCell
    · decide +kernel
    · exact part_erke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erko
  · apply takeCell
    · decide +kernel
    · exact part_erkp
  · apply takeCell
    · decide +kernel
    · exact part_erkq
  · decide +kernel
  · decide +kernel

theorem part_erla : scan (.fork initial deck) 14 f_erla 4 1274 5810 = true := by decide +kernel
theorem part_erlb : scan (.fork initial deck) 14 f_erlb 4 2274 5811 = true := by decide +kernel
theorem part_erld : scan (.fork initial deck) 14 f_erld 4 4274 5813 = true := by decide +kernel
theorem part_erlf : scan (.fork initial deck) 14 f_erlf 4 6274 5815 = true := by decide +kernel
theorem part_erlg : scan (.fork initial deck) 14 f_erlg 4 7274 5816 = true := by decide +kernel
theorem part_erlh : scan (.fork initial deck) 14 f_erlh 4 8274 5817 = true := by decide +kernel
theorem part_erlj : scan (.fork initial deck) 14 f_erlj 4 10274 5819 = true := by decide +kernel
theorem part_erl : scan (.fork initial deck) 15 f_erl 3 1274 581 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_erla
  · apply takeCell
    · decide +kernel
    · exact part_erlb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erld
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erlf
  · apply takeCell
    · decide +kernel
    · exact part_erlg
  · apply takeCell
    · decide +kernel
    · exact part_erlh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erlj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_erm : scan (.fork initial deck) 15 f_erm 3 1374 582 = true := by decide +kernel
theorem part_ern : scan (.fork initial deck) 15 f_ern 3 1474 583 = true := by decide +kernel
theorem part_eroh : scan (.fork initial deck) 14 f_eroh 4 8574 5847 = true := by decide +kernel
theorem part_eroj : scan (.fork initial deck) 14 f_eroj 4 10574 5849 = true := by decide +kernel
theorem part_erom : scan (.fork initial deck) 14 f_erom 4 13574 5852 = true := by decide +kernel
theorem part_ero : scan (.fork initial deck) 15 f_ero 3 1574 584 = true := by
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
    · exact part_eroh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eroj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_erom
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_erp : scan (.fork initial deck) 15 f_erp 3 1674 585 = true := by decide +kernel
theorem part_errf : scan (.fork initial deck) 14 f_errf 4 6874 5875 = true := by decide +kernel
theorem part_errg : scan (.fork initial deck) 14 f_errg 4 7874 5876 = true := by decide +kernel
theorem part_errj : scan (.fork initial deck) 14 f_errj 4 10874 5879 = true := by decide +kernel
theorem part_errn : scan (.fork initial deck) 14 f_errn 4 14874 5883 = true := by decide +kernel
theorem part_errp : scan (.fork initial deck) 14 f_errp 4 16874 5885 = true := by decide +kernel
theorem part_errr : scan (.fork initial deck) 14 f_errr 4 18874 5887 = true := by decide +kernel
theorem part_errs : scan (.fork initial deck) 14 f_errs 4 19874 5888 = true := by decide +kernel
theorem part_err : scan (.fork initial deck) 15 f_err 3 1874 587 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_errf
  · apply takeCell
    · decide +kernel
    · exact part_errg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_errj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_errn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_errp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_errr
  · apply takeCell
    · decide +kernel
    · exact part_errs

theorem part_er : scan (.fork initial deck) 16 f_er 2 174 57 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_era
  · apply takeCell
    · decide +kernel
    · exact part_erb
  · apply takeCell
    · decide +kernel
    · exact part_erc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ere
  · apply takeCell
    · decide +kernel
    · exact part_erf
  · apply takeCell
    · decide +kernel
    · exact part_erg
  · apply takeCell
    · decide +kernel
    · exact part_erh
  · apply takeCell
    · decide +kernel
    · exact part_eri
  · apply takeCell
    · decide +kernel
    · exact part_erj
  · apply takeCell
    · decide +kernel
    · exact part_erk
  · apply takeCell
    · decide +kernel
    · exact part_erl
  · apply takeCell
    · decide +kernel
    · exact part_erm
  · apply takeCell
    · decide +kernel
    · exact part_ern
  · apply takeCell
    · decide +kernel
    · exact part_ero
  · apply takeCell
    · decide +kernel
    · exact part_erp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_err
  · decide +kernel

theorem part_esa : scan (.fork initial deck) 15 f_esa 3 184 580 = true := by decide +kernel
theorem part_esb : scan (.fork initial deck) 15 f_esb 3 284 581 = true := by decide +kernel
theorem part_esca : scan (.fork initial deck) 14 f_esca 4 384 5820 = true := by decide +kernel
theorem part_escc : scan (.fork initial deck) 14 f_escc 4 2384 5822 = true := by decide +kernel
theorem part_esce : scan (.fork initial deck) 14 f_esce 4 4384 5824 = true := by decide +kernel
theorem part_esci : scan (.fork initial deck) 14 f_esci 4 8384 5828 = true := by decide +kernel
theorem part_escl : scan (.fork initial deck) 14 f_escl 4 11384 5831 = true := by decide +kernel
theorem part_escm : scan (.fork initial deck) 14 f_escm 4 12384 5832 = true := by decide +kernel
theorem part_escq : scan (.fork initial deck) 14 f_escq 4 16384 5836 = true := by decide +kernel
theorem part_esc : scan (.fork initial deck) 15 f_esc 3 384 582 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_esca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_escc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esce
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esci
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_escl
  · apply takeCell
    · decide +kernel
    · exact part_escm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_escq
  · decide +kernel
  · decide +kernel

theorem part_esd : scan (.fork initial deck) 15 f_esd 3 484 583 = true := by decide +kernel
theorem part_esf : scan (.fork initial deck) 15 f_esf 3 684 585 = true := by decide +kernel
theorem part_esgd : scan (.fork initial deck) 14 f_esgd 4 3784 5863 = true := by decide +kernel
theorem part_esgg : scan (.fork initial deck) 14 f_esgg 4 6784 5866 = true := by decide +kernel
theorem part_esgh : scan (.fork initial deck) 14 f_esgh 4 7784 5867 = true := by decide +kernel
theorem part_esgi : scan (.fork initial deck) 14 f_esgi 4 8784 5868 = true := by decide +kernel
theorem part_esgk : scan (.fork initial deck) 14 f_esgk 4 10784 5870 = true := by decide +kernel
theorem part_esgm : scan (.fork initial deck) 14 f_esgm 4 12784 5872 = true := by decide +kernel
theorem part_esgq : scan (.fork initial deck) 14 f_esgq 4 16784 5876 = true := by decide +kernel
theorem part_esg : scan (.fork initial deck) 15 f_esg 3 784 586 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esgd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esgg
  · apply takeCell
    · decide +kernel
    · exact part_esgh
  · apply takeCell
    · decide +kernel
    · exact part_esgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esgq
  · decide +kernel
  · decide +kernel

theorem part_esh : scan (.fork initial deck) 15 f_esh 3 884 587 = true := by decide +kernel
theorem part_esk : scan (.fork initial deck) 15 f_esk 3 1184 590 = true := by decide +kernel
theorem part_esld : scan (.fork initial deck) 14 f_esld 4 4284 5913 = true := by decide +kernel
theorem part_eslh : scan (.fork initial deck) 14 f_eslh 4 8284 5917 = true := by decide +kernel
theorem part_esli : scan (.fork initial deck) 14 f_esli 4 9284 5918 = true := by decide +kernel
theorem part_eslj : scan (.fork initial deck) 14 f_eslj 4 10284 5919 = true := by decide +kernel
theorem part_esln : scan (.fork initial deck) 14 f_esln 4 14284 5923 = true := by decide +kernel
theorem part_eslq : scan (.fork initial deck) 14 f_eslq 4 17284 5926 = true := by decide +kernel
theorem part_eslr : scan (.fork initial deck) 14 f_eslr 4 18284 5927 = true := by decide +kernel
theorem part_esl : scan (.fork initial deck) 15 f_esl 3 1284 591 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esld
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eslh
  · apply takeCell
    · decide +kernel
    · exact part_esli
  · apply takeCell
    · decide +kernel
    · exact part_eslj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esln
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_eslq
  · apply takeCell
    · decide +kernel
    · exact part_eslr
  · decide +kernel

theorem part_esmc : scan (.fork initial deck) 14 f_esmc 4 3384 5922 = true := by decide +kernel
theorem part_esmd : scan (.fork initial deck) 14 f_esmd 4 4384 5923 = true := by decide +kernel
theorem part_esmg : scan (.fork initial deck) 14 f_esmg 4 7384 5926 = true := by decide +kernel
theorem part_esmh : scan (.fork initial deck) 14 f_esmh 4 8384 5927 = true := by decide +kernel
theorem part_esmi : scan (.fork initial deck) 14 f_esmi 4 9384 5928 = true := by decide +kernel
theorem part_esmj : scan (.fork initial deck) 14 f_esmj 4 10384 5929 = true := by decide +kernel
theorem part_esm : scan (.fork initial deck) 15 f_esm 3 1384 592 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esmc
  · apply takeCell
    · decide +kernel
    · exact part_esmd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esmg
  · apply takeCell
    · decide +kernel
    · exact part_esmh
  · apply takeCell
    · decide +kernel
    · exact part_esmi
  · apply takeCell
    · decide +kernel
    · exact part_esmj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_esn : scan (.fork initial deck) 15 f_esn 3 1484 593 = true := by decide +kernel
theorem part_eso : scan (.fork initial deck) 15 f_eso 3 1584 594 = true := by decide +kernel
theorem part_esqc : scan (.fork initial deck) 14 f_esqc 4 3784 5962 = true := by decide +kernel
theorem part_esqe : scan (.fork initial deck) 14 f_esqe 4 5784 5964 = true := by decide +kernel
theorem part_esqg : scan (.fork initial deck) 14 f_esqg 4 7784 5966 = true := by decide +kernel
theorem part_esqq : scan (.fork initial deck) 14 f_esqq 4 17784 5976 = true := by decide +kernel
theorem part_esq : scan (.fork initial deck) 15 f_esq 3 1784 596 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esqc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esqe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esqg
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
    · exact part_esqq
  · decide +kernel
  · decide +kernel

theorem part_ess : scan (.fork initial deck) 15 f_ess 3 1984 598 = true := by decide +kernel
theorem part_es : scan (.fork initial deck) 16 f_es 2 184 58 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_esa
  · apply takeCell
    · decide +kernel
    · exact part_esb
  · apply takeCell
    · decide +kernel
    · exact part_esc
  · apply takeCell
    · decide +kernel
    · exact part_esd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esf
  · apply takeCell
    · decide +kernel
    · exact part_esg
  · apply takeCell
    · decide +kernel
    · exact part_esh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esk
  · apply takeCell
    · decide +kernel
    · exact part_esl
  · apply takeCell
    · decide +kernel
    · exact part_esm
  · apply takeCell
    · decide +kernel
    · exact part_esn
  · apply takeCell
    · decide +kernel
    · exact part_eso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_esq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ess

theorem part_e : scan (.fork initial deck) 17 f_e 1 4 4 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ea
  · apply takeCell
    · decide +kernel
    · exact part_eb
  · apply takeCell
    · decide +kernel
    · exact part_ec
  · apply takeCell
    · decide +kernel
    · exact part_ed
  · apply takeCell
    · decide +kernel
    · exact part_ee
  · apply takeCell
    · decide +kernel
    · exact part_ef
  · apply takeCell
    · decide +kernel
    · exact part_eg
  · apply takeCell
    · decide +kernel
    · exact part_eh
  · apply takeCell
    · decide +kernel
    · exact part_ei
  · apply takeCell
    · decide +kernel
    · exact part_ej
  · apply takeCell
    · decide +kernel
    · exact part_ek
  · apply takeCell
    · decide +kernel
    · exact part_el
  · apply takeCell
    · decide +kernel
    · exact part_em
  · apply takeCell
    · decide +kernel
    · exact part_en
  · apply takeCell
    · decide +kernel
    · exact part_eo
  · apply takeCell
    · decide +kernel
    · exact part_ep
  · apply takeCell
    · decide +kernel
    · exact part_eq
  · apply takeCell
    · decide +kernel
    · exact part_er
  · apply takeCell
    · decide +kernel
    · exact part_es

end FourPhase.Prefix.Exacts
