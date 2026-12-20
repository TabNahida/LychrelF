import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_paga : scan (.fork initial deck) 14 f_paga 4 615 15060 = true := by decide +kernel
theorem part_pagb : scan (.fork initial deck) 14 f_pagb 4 1615 15061 = true := by decide +kernel
theorem part_pagc : scan (.fork initial deck) 14 f_pagc 4 2615 15062 = true := by decide +kernel
theorem part_pagl : scan (.fork initial deck) 14 f_pagl 4 11615 15071 = true := by decide +kernel
theorem part_pag : scan (.fork initial deck) 15 f_pag 3 615 1506 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_paga
  · apply takeCell
    · decide +kernel
    · exact part_pagb
  · apply takeCell
    · decide +kernel
    · exact part_pagc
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
    · exact part_pagl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_paha : scan (.fork initial deck) 14 f_paha 4 715 15070 = true := by decide +kernel
theorem part_pahi : scan (.fork initial deck) 14 f_pahi 4 8715 15078 = true := by decide +kernel
theorem part_pahm : scan (.fork initial deck) 14 f_pahm 4 12715 15082 = true := by decide +kernel
theorem part_pahr : scan (.fork initial deck) 14 f_pahr 4 17715 15087 = true := by decide +kernel
theorem part_pah : scan (.fork initial deck) 15 f_pah 3 715 1507 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_paha
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pahi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pahm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pahr
  · decide +kernel

theorem part_paj : scan (.fork initial deck) 15 f_paj 3 915 1509 = true := by decide +kernel
theorem part_pak : scan (.fork initial deck) 15 f_pak 3 1015 1510 = true := by decide +kernel
theorem part_pal : scan (.fork initial deck) 15 f_pal 3 1115 1511 = true := by decide +kernel
theorem part_pamb : scan (.fork initial deck) 14 f_pamb 4 2215 15121 = true := by decide +kernel
theorem part_pamc : scan (.fork initial deck) 14 f_pamc 4 3215 15122 = true := by decide +kernel
theorem part_pamd : scan (.fork initial deck) 14 f_pamd 4 4215 15123 = true := by decide +kernel
theorem part_pamj : scan (.fork initial deck) 14 f_pamj 4 10215 15129 = true := by decide +kernel
theorem part_pam : scan (.fork initial deck) 15 f_pam 3 1215 1512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pamb
  · apply takeCell
    · decide +kernel
    · exact part_pamc
  · apply takeCell
    · decide +kernel
    · exact part_pamd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pamj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pan : scan (.fork initial deck) 15 f_pan 3 1315 1513 = true := by decide +kernel
theorem part_pao : scan (.fork initial deck) 15 f_pao 3 1415 1514 = true := by decide +kernel
theorem part_pap : scan (.fork initial deck) 15 f_pap 3 1515 1515 = true := by decide +kernel
theorem part_paq : scan (.fork initial deck) 15 f_paq 3 1615 1516 = true := by decide +kernel
theorem part_par : scan (.fork initial deck) 15 f_par 3 1715 1517 = true := by decide +kernel
theorem part_pa : scan (.fork initial deck) 16 f_pa 2 15 150 = true := by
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
    · exact part_pag
  · apply takeCell
    · decide +kernel
    · exact part_pah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_paj
  · apply takeCell
    · decide +kernel
    · exact part_pak
  · apply takeCell
    · decide +kernel
    · exact part_pal
  · apply takeCell
    · decide +kernel
    · exact part_pam
  · apply takeCell
    · decide +kernel
    · exact part_pan
  · apply takeCell
    · decide +kernel
    · exact part_pao
  · apply takeCell
    · decide +kernel
    · exact part_pap
  · apply takeCell
    · decide +kernel
    · exact part_paq
  · apply takeCell
    · decide +kernel
    · exact part_par
  · decide +kernel

theorem part_pba : scan (.fork initial deck) 15 f_pba 3 25 1510 = true := by decide +kernel
theorem part_pbc : scan (.fork initial deck) 15 f_pbc 3 225 1512 = true := by decide +kernel
theorem part_pbe : scan (.fork initial deck) 15 f_pbe 3 425 1514 = true := by decide +kernel
theorem part_pbg : scan (.fork initial deck) 15 f_pbg 3 625 1516 = true := by decide +kernel
theorem part_pb : scan (.fork initial deck) 16 f_pb 2 25 151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pba
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pbc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pbe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pbg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pcj : scan (.fork initial deck) 15 f_pcj 3 935 1529 = true := by decide +kernel
theorem part_pck : scan (.fork initial deck) 15 f_pck 3 1035 1530 = true := by decide +kernel
theorem part_pcl : scan (.fork initial deck) 15 f_pcl 3 1135 1531 = true := by decide +kernel
theorem part_pcn : scan (.fork initial deck) 15 f_pcn 3 1335 1533 = true := by decide +kernel
theorem part_pco : scan (.fork initial deck) 15 f_pco 3 1435 1534 = true := by decide +kernel
theorem part_pcp : scan (.fork initial deck) 15 f_pcp 3 1535 1535 = true := by decide +kernel
theorem part_pcq : scan (.fork initial deck) 15 f_pcq 3 1635 1536 = true := by decide +kernel
theorem part_pcs : scan (.fork initial deck) 15 f_pcs 3 1835 1538 = true := by decide +kernel
theorem part_pc : scan (.fork initial deck) 16 f_pc 2 35 152 = true := by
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
    · exact part_pcj
  · apply takeCell
    · decide +kernel
    · exact part_pck
  · apply takeCell
    · decide +kernel
    · exact part_pcl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pcn
  · apply takeCell
    · decide +kernel
    · exact part_pco
  · apply takeCell
    · decide +kernel
    · exact part_pcp
  · apply takeCell
    · decide +kernel
    · exact part_pcq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pcs

theorem part_pdac : scan (.fork initial deck) 14 f_pdac 4 2045 15302 = true := by decide +kernel
theorem part_pdae : scan (.fork initial deck) 14 f_pdae 4 4045 15304 = true := by decide +kernel
theorem part_pdag : scan (.fork initial deck) 14 f_pdag 4 6045 15306 = true := by decide +kernel
theorem part_pdah : scan (.fork initial deck) 14 f_pdah 4 7045 15307 = true := by decide +kernel
theorem part_pdai : scan (.fork initial deck) 14 f_pdai 4 8045 15308 = true := by decide +kernel
theorem part_pdak : scan (.fork initial deck) 14 f_pdak 4 10045 15310 = true := by decide +kernel
theorem part_pdal : scan (.fork initial deck) 14 f_pdal 4 11045 15311 = true := by decide +kernel
theorem part_pda : scan (.fork initial deck) 15 f_pda 3 45 1530 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdae
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdag
  · apply takeCell
    · decide +kernel
    · exact part_pdah
  · apply takeCell
    · decide +kernel
    · exact part_pdai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdak
  · apply takeCell
    · decide +kernel
    · exact part_pdal
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pdb : scan (.fork initial deck) 15 f_pdb 3 145 1531 = true := by decide +kernel
theorem part_pdca : scan (.fork initial deck) 14 f_pdca 4 245 15320 = true := by decide +kernel
theorem part_pdcb : scan (.fork initial deck) 14 f_pdcb 4 1245 15321 = true := by decide +kernel
theorem part_pdcc : scan (.fork initial deck) 14 f_pdcc 4 2245 15322 = true := by decide +kernel
theorem part_pdcd : scan (.fork initial deck) 14 f_pdcd 4 3245 15323 = true := by decide +kernel
theorem part_pdcg : scan (.fork initial deck) 14 f_pdcg 4 6245 15326 = true := by decide +kernel
theorem part_pdci : scan (.fork initial deck) 14 f_pdci 4 8245 15328 = true := by decide +kernel
theorem part_pdck : scan (.fork initial deck) 14 f_pdck 4 10245 15330 = true := by decide +kernel
theorem part_pdcl : scan (.fork initial deck) 14 f_pdcl 4 11245 15331 = true := by decide +kernel
theorem part_pdcm : scan (.fork initial deck) 14 f_pdcm 4 12245 15332 = true := by decide +kernel
theorem part_pdc : scan (.fork initial deck) 15 f_pdc 3 245 1532 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pdca
  · apply takeCell
    · decide +kernel
    · exact part_pdcb
  · apply takeCell
    · decide +kernel
    · exact part_pdcc
  · apply takeCell
    · decide +kernel
    · exact part_pdcd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdcg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdci
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdck
  · apply takeCell
    · decide +kernel
    · exact part_pdcl
  · apply takeCell
    · decide +kernel
    · exact part_pdcm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pddo : scan (.fork initial deck) 14 f_pddo 4 14345 15344 = true := by decide +kernel
theorem part_pddp : scan (.fork initial deck) 14 f_pddp 4 15345 15345 = true := by decide +kernel
theorem part_pddr : scan (.fork initial deck) 14 f_pddr 4 17345 15347 = true := by decide +kernel
theorem part_pdd : scan (.fork initial deck) 15 f_pdd 3 345 1533 = true := by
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
    · exact part_pddo
  · apply takeCell
    · decide +kernel
    · exact part_pddp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pddr
  · decide +kernel

theorem part_pdea : scan (.fork initial deck) 14 f_pdea 4 445 15340 = true := by decide +kernel
theorem part_pdeb : scan (.fork initial deck) 14 f_pdeb 4 1445 15341 = true := by decide +kernel
theorem part_pdec : scan (.fork initial deck) 14 f_pdec 4 2445 15342 = true := by decide +kernel
theorem part_pded : scan (.fork initial deck) 14 f_pded 4 3445 15343 = true := by decide +kernel
theorem part_pdee : scan (.fork initial deck) 14 f_pdee 4 4445 15344 = true := by decide +kernel
theorem part_pdef : scan (.fork initial deck) 14 f_pdef 4 5445 15345 = true := by decide +kernel
theorem part_pdeh : scan (.fork initial deck) 14 f_pdeh 4 7445 15347 = true := by decide +kernel
theorem part_pdek : scan (.fork initial deck) 14 f_pdek 4 10445 15350 = true := by decide +kernel
theorem part_pdel : scan (.fork initial deck) 14 f_pdel 4 11445 15351 = true := by decide +kernel
theorem part_pdem : scan (.fork initial deck) 14 f_pdem 4 12445 15352 = true := by decide +kernel
theorem part_pdeo : scan (.fork initial deck) 14 f_pdeo 4 14445 15354 = true := by decide +kernel
theorem part_pde : scan (.fork initial deck) 15 f_pde 3 445 1534 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pdea
  · apply takeCell
    · decide +kernel
    · exact part_pdeb
  · apply takeCell
    · decide +kernel
    · exact part_pdec
  · apply takeCell
    · decide +kernel
    · exact part_pded
  · apply takeCell
    · decide +kernel
    · exact part_pdee
  · apply takeCell
    · decide +kernel
    · exact part_pdef
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdeh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdek
  · apply takeCell
    · decide +kernel
    · exact part_pdel
  · apply takeCell
    · decide +kernel
    · exact part_pdem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdeo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pdf : scan (.fork initial deck) 15 f_pdf 3 545 1535 = true := by decide +kernel
theorem part_pdga : scan (.fork initial deck) 14 f_pdga 4 645 15360 = true := by decide +kernel
theorem part_pdgb : scan (.fork initial deck) 14 f_pdgb 4 1645 15361 = true := by decide +kernel
theorem part_pdgi : scan (.fork initial deck) 14 f_pdgi 4 8645 15368 = true := by decide +kernel
theorem part_pdgj : scan (.fork initial deck) 14 f_pdgj 4 9645 15369 = true := by decide +kernel
theorem part_pdgk : scan (.fork initial deck) 14 f_pdgk 4 10645 15370 = true := by decide +kernel
theorem part_pdg : scan (.fork initial deck) 15 f_pdg 3 645 1536 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pdga
  · apply takeCell
    · decide +kernel
    · exact part_pdgb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pdgi
  · apply takeCell
    · decide +kernel
    · exact part_pdgj
  · apply takeCell
    · decide +kernel
    · exact part_pdgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pd : scan (.fork initial deck) 16 f_pd 2 45 153 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pda
  · apply takeCell
    · decide +kernel
    · exact part_pdb
  · apply takeCell
    · decide +kernel
    · exact part_pdc
  · apply takeCell
    · decide +kernel
    · exact part_pdd
  · apply takeCell
    · decide +kernel
    · exact part_pde
  · apply takeCell
    · decide +kernel
    · exact part_pdf
  · apply takeCell
    · decide +kernel
    · exact part_pdg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pej : scan (.fork initial deck) 15 f_pej 3 955 1549 = true := by decide +kernel
theorem part_pek : scan (.fork initial deck) 15 f_pek 3 1055 1550 = true := by decide +kernel
theorem part_pel : scan (.fork initial deck) 15 f_pel 3 1155 1551 = true := by decide +kernel
theorem part_pem : scan (.fork initial deck) 15 f_pem 3 1255 1552 = true := by decide +kernel
theorem part_pen : scan (.fork initial deck) 15 f_pen 3 1355 1553 = true := by decide +kernel
theorem part_peo : scan (.fork initial deck) 15 f_peo 3 1455 1554 = true := by decide +kernel
theorem part_pep : scan (.fork initial deck) 15 f_pep 3 1555 1555 = true := by decide +kernel
theorem part_peq : scan (.fork initial deck) 15 f_peq 3 1655 1556 = true := by decide +kernel
theorem part_per : scan (.fork initial deck) 15 f_per 3 1755 1557 = true := by decide +kernel
theorem part_pes : scan (.fork initial deck) 15 f_pes 3 1855 1558 = true := by decide +kernel
theorem part_pe : scan (.fork initial deck) 16 f_pe 2 55 154 = true := by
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
    · exact part_pej
  · apply takeCell
    · decide +kernel
    · exact part_pek
  · apply takeCell
    · decide +kernel
    · exact part_pel
  · apply takeCell
    · decide +kernel
    · exact part_pem
  · apply takeCell
    · decide +kernel
    · exact part_pen
  · apply takeCell
    · decide +kernel
    · exact part_peo
  · apply takeCell
    · decide +kernel
    · exact part_pep
  · apply takeCell
    · decide +kernel
    · exact part_peq
  · apply takeCell
    · decide +kernel
    · exact part_per
  · apply takeCell
    · decide +kernel
    · exact part_pes

theorem part_pfb : scan (.fork initial deck) 15 f_pfb 3 165 1551 = true := by decide +kernel
theorem part_pfc : scan (.fork initial deck) 15 f_pfc 3 265 1552 = true := by decide +kernel
theorem part_pfd : scan (.fork initial deck) 15 f_pfd 3 365 1553 = true := by decide +kernel
theorem part_pfe : scan (.fork initial deck) 15 f_pfe 3 465 1554 = true := by decide +kernel
theorem part_pfg : scan (.fork initial deck) 15 f_pfg 3 665 1556 = true := by decide +kernel
theorem part_pfj : scan (.fork initial deck) 15 f_pfj 3 965 1559 = true := by decide +kernel
theorem part_pfk : scan (.fork initial deck) 15 f_pfk 3 1065 1560 = true := by decide +kernel
theorem part_pf : scan (.fork initial deck) 16 f_pf 2 65 155 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pfb
  · apply takeCell
    · decide +kernel
    · exact part_pfc
  · apply takeCell
    · decide +kernel
    · exact part_pfd
  · apply takeCell
    · decide +kernel
    · exact part_pfe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pfj
  · apply takeCell
    · decide +kernel
    · exact part_pfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pgj : scan (.fork initial deck) 15 f_pgj 3 975 1569 = true := by decide +kernel
theorem part_pgm : scan (.fork initial deck) 15 f_pgm 3 1275 1572 = true := by decide +kernel
theorem part_pgn : scan (.fork initial deck) 15 f_pgn 3 1375 1573 = true := by decide +kernel
theorem part_pgp : scan (.fork initial deck) 15 f_pgp 3 1575 1575 = true := by decide +kernel
theorem part_pgq : scan (.fork initial deck) 15 f_pgq 3 1675 1576 = true := by decide +kernel
theorem part_pgr : scan (.fork initial deck) 15 f_pgr 3 1775 1577 = true := by decide +kernel
theorem part_pg : scan (.fork initial deck) 16 f_pg 2 75 156 = true := by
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
    · exact part_pgj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pgm
  · apply takeCell
    · decide +kernel
    · exact part_pgn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pgp
  · apply takeCell
    · decide +kernel
    · exact part_pgq
  · apply takeCell
    · decide +kernel
    · exact part_pgr
  · decide +kernel

theorem part_phaa : scan (.fork initial deck) 14 f_phaa 4 85 15700 = true := by decide +kernel
theorem part_phad : scan (.fork initial deck) 14 f_phad 4 3085 15703 = true := by decide +kernel
theorem part_phae : scan (.fork initial deck) 14 f_phae 4 4085 15704 = true := by decide +kernel
theorem part_pha : scan (.fork initial deck) 15 f_pha 3 85 1570 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_phaa
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_phad
  · apply takeCell
    · decide +kernel
    · exact part_phae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_phb : scan (.fork initial deck) 15 f_phb 3 185 1571 = true := by decide +kernel
theorem part_phcad : scan (.fork initial deck) 13 f_phcad 5 30285 157203 = true := by decide +kernel
theorem part_phcae : scan (.fork initial deck) 13 f_phcae 5 40285 157204 = true := by decide +kernel
theorem part_phcal : scan (.fork initial deck) 13 f_phcal 5 110285 157211 = true := by decide +kernel
theorem part_phca : scan (.fork initial deck) 14 f_phca 4 285 15720 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_phcad
  · apply takeCell
    · decide +kernel
    · exact part_phcae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_phcal
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_phcb : scan (.fork initial deck) 14 f_phcb 4 1285 15721 = true := by decide +kernel
theorem part_phc : scan (.fork initial deck) 15 f_phc 3 285 1572 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_phca
  · apply takeCell
    · decide +kernel
    · exact part_phcb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_phd : scan (.fork initial deck) 15 f_phd 3 385 1573 = true := by decide +kernel
theorem part_phe : scan (.fork initial deck) 15 f_phe 3 485 1574 = true := by decide +kernel
theorem part_phf : scan (.fork initial deck) 15 f_phf 3 585 1575 = true := by decide +kernel
theorem part_phg : scan (.fork initial deck) 15 f_phg 3 685 1576 = true := by decide +kernel
theorem part_phh : scan (.fork initial deck) 15 f_phh 3 785 1577 = true := by decide +kernel
theorem part_phi : scan (.fork initial deck) 15 f_phi 3 885 1578 = true := by decide +kernel
theorem part_phjj : scan (.fork initial deck) 14 f_phjj 4 9985 15799 = true := by decide +kernel
theorem part_phjr : scan (.fork initial deck) 14 f_phjr 4 17985 15807 = true := by decide +kernel
theorem part_phj : scan (.fork initial deck) 15 f_phj 3 985 1579 = true := by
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
    · exact part_phjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_phjr
  · decide +kernel

theorem part_phk : scan (.fork initial deck) 15 f_phk 3 1085 1580 = true := by decide +kernel
theorem part_ph : scan (.fork initial deck) 16 f_ph 2 85 157 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pha
  · apply takeCell
    · decide +kernel
    · exact part_phb
  · apply takeCell
    · decide +kernel
    · exact part_phc
  · apply takeCell
    · decide +kernel
    · exact part_phd
  · apply takeCell
    · decide +kernel
    · exact part_phe
  · apply takeCell
    · decide +kernel
    · exact part_phf
  · apply takeCell
    · decide +kernel
    · exact part_phg
  · apply takeCell
    · decide +kernel
    · exact part_phh
  · apply takeCell
    · decide +kernel
    · exact part_phi
  · apply takeCell
    · decide +kernel
    · exact part_phj
  · apply takeCell
    · decide +kernel
    · exact part_phk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pijf : scan (.fork initial deck) 14 f_pijf 4 5995 15895 = true := by decide +kernel
theorem part_piji : scan (.fork initial deck) 14 f_piji 4 8995 15898 = true := by decide +kernel
theorem part_pijj : scan (.fork initial deck) 14 f_pijj 4 9995 15899 = true := by decide +kernel
theorem part_pijk : scan (.fork initial deck) 14 f_pijk 4 10995 15900 = true := by decide +kernel
theorem part_pijn : scan (.fork initial deck) 14 f_pijn 4 13995 15903 = true := by decide +kernel
theorem part_pijo : scan (.fork initial deck) 14 f_pijo 4 14995 15904 = true := by decide +kernel
theorem part_pijs : scan (.fork initial deck) 14 f_pijs 4 18995 15908 = true := by decide +kernel
theorem part_pij : scan (.fork initial deck) 15 f_pij 3 995 1589 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pijf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_piji
  · apply takeCell
    · decide +kernel
    · exact part_pijj
  · apply takeCell
    · decide +kernel
    · exact part_pijk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pijn
  · apply takeCell
    · decide +kernel
    · exact part_pijo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pijs

theorem part_pio : scan (.fork initial deck) 15 f_pio 3 1495 1594 = true := by decide +kernel
theorem part_pipaa : scan (.fork initial deck) 13 f_pipaa 5 1595 159500 = true := by decide +kernel
theorem part_pipap : scan (.fork initial deck) 13 f_pipap 5 151595 159515 = true := by decide +kernel
theorem part_pipa : scan (.fork initial deck) 14 f_pipa 4 1595 15950 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pipaa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_pipap
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pipc : scan (.fork initial deck) 14 f_pipc 4 3595 15952 = true := by decide +kernel
theorem part_pipe : scan (.fork initial deck) 14 f_pipe 4 5595 15954 = true := by decide +kernel
theorem part_pipf : scan (.fork initial deck) 14 f_pipf 4 6595 15955 = true := by decide +kernel
theorem part_pipg : scan (.fork initial deck) 14 f_pipg 4 7595 15956 = true := by decide +kernel
theorem part_piph : scan (.fork initial deck) 14 f_piph 4 8595 15957 = true := by decide +kernel
theorem part_pipi : scan (.fork initial deck) 14 f_pipi 4 9595 15958 = true := by decide +kernel
theorem part_pipj : scan (.fork initial deck) 14 f_pipj 4 10595 15959 = true := by decide +kernel
theorem part_pipk : scan (.fork initial deck) 14 f_pipk 4 11595 15960 = true := by decide +kernel
theorem part_pipl : scan (.fork initial deck) 14 f_pipl 4 12595 15961 = true := by decide +kernel
theorem part_pipn : scan (.fork initial deck) 14 f_pipn 4 14595 15963 = true := by decide +kernel
theorem part_pipo : scan (.fork initial deck) 14 f_pipo 4 15595 15964 = true := by decide +kernel
theorem part_pipp : scan (.fork initial deck) 14 f_pipp 4 16595 15965 = true := by decide +kernel
theorem part_pipq : scan (.fork initial deck) 14 f_pipq 4 17595 15966 = true := by decide +kernel
theorem part_piprd : scan (.fork initial deck) 13 f_piprd 5 48595 159673 = true := by decide +kernel
theorem part_pipre : scan (.fork initial deck) 13 f_pipre 5 58595 159674 = true := by decide +kernel
theorem part_piprf : scan (.fork initial deck) 13 f_piprf 5 68595 159675 = true := by decide +kernel
theorem part_piprl : scan (.fork initial deck) 13 f_piprl 5 128595 159681 = true := by decide +kernel
theorem part_piprn : scan (.fork initial deck) 13 f_piprn 5 148595 159683 = true := by decide +kernel
theorem part_pipr : scan (.fork initial deck) 14 f_pipr 4 18595 15967 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_piprd
  · apply takeCell
    · decide +kernel
    · exact part_pipre
  · apply takeCell
    · decide +kernel
    · exact part_piprf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_piprl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_piprn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pip : scan (.fork initial deck) 15 f_pip 3 1595 1595 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pipa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pipc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pipe
  · apply takeCell
    · decide +kernel
    · exact part_pipf
  · apply takeCell
    · decide +kernel
    · exact part_pipg
  · apply takeCell
    · decide +kernel
    · exact part_piph
  · apply takeCell
    · decide +kernel
    · exact part_pipi
  · apply takeCell
    · decide +kernel
    · exact part_pipj
  · apply takeCell
    · decide +kernel
    · exact part_pipk
  · apply takeCell
    · decide +kernel
    · exact part_pipl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pipn
  · apply takeCell
    · decide +kernel
    · exact part_pipo
  · apply takeCell
    · decide +kernel
    · exact part_pipp
  · apply takeCell
    · decide +kernel
    · exact part_pipq
  · apply takeCell
    · decide +kernel
    · exact part_pipr
  · decide +kernel

theorem part_piq : scan (.fork initial deck) 15 f_piq 3 1695 1596 = true := by decide +kernel
theorem part_pirb : scan (.fork initial deck) 14 f_pirb 4 2795 15971 = true := by decide +kernel
theorem part_pire : scan (.fork initial deck) 14 f_pire 4 5795 15974 = true := by decide +kernel
theorem part_pirg : scan (.fork initial deck) 14 f_pirg 4 7795 15976 = true := by decide +kernel
theorem part_pirh : scan (.fork initial deck) 14 f_pirh 4 8795 15977 = true := by decide +kernel
theorem part_piri : scan (.fork initial deck) 14 f_piri 4 9795 15978 = true := by decide +kernel
theorem part_pirk : scan (.fork initial deck) 14 f_pirk 4 11795 15980 = true := by decide +kernel
theorem part_pirm : scan (.fork initial deck) 14 f_pirm 4 13795 15982 = true := by decide +kernel
theorem part_pirr : scan (.fork initial deck) 14 f_pirr 4 18795 15987 = true := by decide +kernel
theorem part_pir : scan (.fork initial deck) 15 f_pir 3 1795 1597 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pirb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pire
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pirg
  · apply takeCell
    · decide +kernel
    · exact part_pirh
  · apply takeCell
    · decide +kernel
    · exact part_piri
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pirk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pirm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pirr
  · decide +kernel

theorem part_pis : scan (.fork initial deck) 15 f_pis 3 1895 1598 = true := by decide +kernel
theorem part_pi : scan (.fork initial deck) 16 f_pi 2 95 158 = true := by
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
    · exact part_pij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pio
  · apply takeCell
    · decide +kernel
    · exact part_pip
  · apply takeCell
    · decide +kernel
    · exact part_piq
  · apply takeCell
    · decide +kernel
    · exact part_pir
  · apply takeCell
    · decide +kernel
    · exact part_pis

theorem part_pjaa : scan (.fork initial deck) 14 f_pjaa 4 105 15900 = true := by decide +kernel
theorem part_pjac : scan (.fork initial deck) 14 f_pjac 4 2105 15902 = true := by decide +kernel
theorem part_pjad : scan (.fork initial deck) 14 f_pjad 4 3105 15903 = true := by decide +kernel
theorem part_pjae : scan (.fork initial deck) 14 f_pjae 4 4105 15904 = true := by decide +kernel
theorem part_pjaf : scan (.fork initial deck) 14 f_pjaf 4 5105 15905 = true := by decide +kernel
theorem part_pjak : scan (.fork initial deck) 14 f_pjak 4 10105 15910 = true := by decide +kernel
theorem part_pjaq : scan (.fork initial deck) 14 f_pjaq 4 16105 15916 = true := by decide +kernel
theorem part_pja : scan (.fork initial deck) 15 f_pja 3 105 1590 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pjaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjac
  · apply takeCell
    · decide +kernel
    · exact part_pjad
  · apply takeCell
    · decide +kernel
    · exact part_pjae
  · apply takeCell
    · decide +kernel
    · exact part_pjaf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjaq
  · decide +kernel
  · decide +kernel

theorem part_pjbb : scan (.fork initial deck) 14 f_pjbb 4 1205 15911 = true := by decide +kernel
theorem part_pjbe : scan (.fork initial deck) 14 f_pjbe 4 4205 15914 = true := by decide +kernel
theorem part_pjbf : scan (.fork initial deck) 14 f_pjbf 4 5205 15915 = true := by decide +kernel
theorem part_pjbi : scan (.fork initial deck) 14 f_pjbi 4 8205 15918 = true := by decide +kernel
theorem part_pjbj : scan (.fork initial deck) 14 f_pjbj 4 9205 15919 = true := by decide +kernel
theorem part_pjbk : scan (.fork initial deck) 14 f_pjbk 4 10205 15920 = true := by decide +kernel
theorem part_pjbn : scan (.fork initial deck) 14 f_pjbn 4 13205 15923 = true := by decide +kernel
theorem part_pjbo : scan (.fork initial deck) 14 f_pjbo 4 14205 15924 = true := by decide +kernel
theorem part_pjbq : scan (.fork initial deck) 14 f_pjbq 4 16205 15926 = true := by decide +kernel
theorem part_pjbr : scan (.fork initial deck) 14 f_pjbr 4 17205 15927 = true := by decide +kernel
theorem part_pjbs : scan (.fork initial deck) 14 f_pjbs 4 18205 15928 = true := by decide +kernel
theorem part_pjb : scan (.fork initial deck) 15 f_pjb 3 205 1591 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjbb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjbe
  · apply takeCell
    · decide +kernel
    · exact part_pjbf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjbi
  · apply takeCell
    · decide +kernel
    · exact part_pjbj
  · apply takeCell
    · decide +kernel
    · exact part_pjbk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjbn
  · apply takeCell
    · decide +kernel
    · exact part_pjbo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjbq
  · apply takeCell
    · decide +kernel
    · exact part_pjbr
  · apply takeCell
    · decide +kernel
    · exact part_pjbs

theorem part_pjcc : scan (.fork initial deck) 14 f_pjcc 4 2305 15922 = true := by decide +kernel
theorem part_pjcd : scan (.fork initial deck) 14 f_pjcd 4 3305 15923 = true := by decide +kernel
theorem part_pjch : scan (.fork initial deck) 14 f_pjch 4 7305 15927 = true := by decide +kernel
theorem part_pjcq : scan (.fork initial deck) 14 f_pjcq 4 16305 15936 = true := by decide +kernel
theorem part_pjcr : scan (.fork initial deck) 14 f_pjcr 4 17305 15937 = true := by decide +kernel
theorem part_pjcs : scan (.fork initial deck) 14 f_pjcs 4 18305 15938 = true := by decide +kernel
theorem part_pjc : scan (.fork initial deck) 15 f_pjc 3 305 1592 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjcc
  · apply takeCell
    · decide +kernel
    · exact part_pjcd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjch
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
    · exact part_pjcq
  · apply takeCell
    · decide +kernel
    · exact part_pjcr
  · apply takeCell
    · decide +kernel
    · exact part_pjcs

theorem part_pjdl : scan (.fork initial deck) 14 f_pjdl 4 11405 15941 = true := by decide +kernel
theorem part_pjdm : scan (.fork initial deck) 14 f_pjdm 4 12405 15942 = true := by decide +kernel
theorem part_pjdo : scan (.fork initial deck) 14 f_pjdo 4 14405 15944 = true := by decide +kernel
theorem part_pjdp : scan (.fork initial deck) 14 f_pjdp 4 15405 15945 = true := by decide +kernel
theorem part_pjdq : scan (.fork initial deck) 14 f_pjdq 4 16405 15946 = true := by decide +kernel
theorem part_pjdr : scan (.fork initial deck) 14 f_pjdr 4 17405 15947 = true := by decide +kernel
theorem part_pjd : scan (.fork initial deck) 15 f_pjd 3 405 1593 = true := by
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
    · exact part_pjdl
  · apply takeCell
    · decide +kernel
    · exact part_pjdm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjdo
  · apply takeCell
    · decide +kernel
    · exact part_pjdp
  · apply takeCell
    · decide +kernel
    · exact part_pjdq
  · apply takeCell
    · decide +kernel
    · exact part_pjdr
  · decide +kernel

theorem part_pjef : scan (.fork initial deck) 14 f_pjef 4 5505 15945 = true := by decide +kernel
theorem part_pjeg : scan (.fork initial deck) 14 f_pjeg 4 6505 15946 = true := by decide +kernel
theorem part_pjei : scan (.fork initial deck) 14 f_pjei 4 8505 15948 = true := by decide +kernel
theorem part_pjej : scan (.fork initial deck) 14 f_pjej 4 9505 15949 = true := by decide +kernel
theorem part_pje : scan (.fork initial deck) 15 f_pje 3 505 1594 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjef
  · apply takeCell
    · decide +kernel
    · exact part_pjeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjei
  · apply takeCell
    · decide +kernel
    · exact part_pjej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pjf : scan (.fork initial deck) 15 f_pjf 3 605 1595 = true := by decide +kernel
theorem part_pjga : scan (.fork initial deck) 14 f_pjga 4 705 15960 = true := by decide +kernel
theorem part_pjgc : scan (.fork initial deck) 14 f_pjgc 4 2705 15962 = true := by decide +kernel
theorem part_pjge : scan (.fork initial deck) 14 f_pjge 4 4705 15964 = true := by decide +kernel
theorem part_pjgi : scan (.fork initial deck) 14 f_pjgi 4 8705 15968 = true := by decide +kernel
theorem part_pjgk : scan (.fork initial deck) 14 f_pjgk 4 10705 15970 = true := by decide +kernel
theorem part_pjgl : scan (.fork initial deck) 14 f_pjgl 4 11705 15971 = true := by decide +kernel
theorem part_pjg : scan (.fork initial deck) 15 f_pjg 3 705 1596 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pjga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjge
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjgk
  · apply takeCell
    · decide +kernel
    · exact part_pjgl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pjh : scan (.fork initial deck) 15 f_pjh 3 805 1597 = true := by decide +kernel
theorem part_pji : scan (.fork initial deck) 15 f_pji 3 905 1598 = true := by decide +kernel
theorem part_pjj : scan (.fork initial deck) 15 f_pjj 3 1005 1599 = true := by decide +kernel
theorem part_pjkb : scan (.fork initial deck) 14 f_pjkb 4 2105 16001 = true := by decide +kernel
theorem part_pjkc : scan (.fork initial deck) 14 f_pjkc 4 3105 16002 = true := by decide +kernel
theorem part_pjkj : scan (.fork initial deck) 14 f_pjkj 4 10105 16009 = true := by decide +kernel
theorem part_pjkkb : scan (.fork initial deck) 13 f_pjkkb 5 21105 160101 = true := by decide +kernel
theorem part_pjkke : scan (.fork initial deck) 13 f_pjkke 5 51105 160104 = true := by decide +kernel
theorem part_pjkkk : scan (.fork initial deck) 13 f_pjkkk 5 111105 160110 = true := by decide +kernel
theorem part_pjkkm : scan (.fork initial deck) 13 f_pjkkm 5 131105 160112 = true := by decide +kernel
theorem part_pjkko : scan (.fork initial deck) 13 f_pjkko 5 151105 160114 = true := by decide +kernel
theorem part_pjkk : scan (.fork initial deck) 14 f_pjkk 4 11105 16010 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkkb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pjkm : scan (.fork initial deck) 14 f_pjkm 4 13105 16012 = true := by decide +kernel
theorem part_pjko : scan (.fork initial deck) 14 f_pjko 4 15105 16014 = true := by decide +kernel
theorem part_pjk : scan (.fork initial deck) 15 f_pjk 3 1105 1600 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkb
  · apply takeCell
    · decide +kernel
    · exact part_pjkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkj
  · apply takeCell
    · decide +kernel
    · exact part_pjkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pjl : scan (.fork initial deck) 15 f_pjl 3 1205 1601 = true := by decide +kernel
theorem part_pjma : scan (.fork initial deck) 14 f_pjma 4 1305 16020 = true := by decide +kernel
theorem part_pjmb : scan (.fork initial deck) 14 f_pjmb 4 2305 16021 = true := by decide +kernel
theorem part_pjmc : scan (.fork initial deck) 14 f_pjmc 4 3305 16022 = true := by decide +kernel
theorem part_pjmd : scan (.fork initial deck) 14 f_pjmd 4 4305 16023 = true := by decide +kernel
theorem part_pjmed : scan (.fork initial deck) 13 f_pjmed 5 35305 160243 = true := by decide +kernel
theorem part_pjmee : scan (.fork initial deck) 13 f_pjmee 5 45305 160244 = true := by decide +kernel
theorem part_pjmeg : scan (.fork initial deck) 13 f_pjmeg 5 65305 160246 = true := by decide +kernel
theorem part_pjme : scan (.fork initial deck) 14 f_pjme 4 5305 16024 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjmed
  · apply takeCell
    · decide +kernel
    · exact part_pjmee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjmeg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pjmf : scan (.fork initial deck) 14 f_pjmf 4 6305 16025 = true := by decide +kernel
theorem part_pjmg : scan (.fork initial deck) 14 f_pjmg 4 7305 16026 = true := by decide +kernel
theorem part_pjmh : scan (.fork initial deck) 14 f_pjmh 4 8305 16027 = true := by decide +kernel
theorem part_pjmi : scan (.fork initial deck) 14 f_pjmi 4 9305 16028 = true := by decide +kernel
theorem part_pjmj : scan (.fork initial deck) 14 f_pjmj 4 10305 16029 = true := by decide +kernel
theorem part_pjmk : scan (.fork initial deck) 14 f_pjmk 4 11305 16030 = true := by decide +kernel
theorem part_pjml : scan (.fork initial deck) 14 f_pjml 4 12305 16031 = true := by decide +kernel
theorem part_pjmm : scan (.fork initial deck) 14 f_pjmm 4 13305 16032 = true := by decide +kernel
theorem part_pjmn : scan (.fork initial deck) 14 f_pjmn 4 14305 16033 = true := by decide +kernel
theorem part_pjmo : scan (.fork initial deck) 14 f_pjmo 4 15305 16034 = true := by decide +kernel
theorem part_pjmq : scan (.fork initial deck) 14 f_pjmq 4 17305 16036 = true := by decide +kernel
theorem part_pjm : scan (.fork initial deck) 15 f_pjm 3 1305 1602 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pjma
  · apply takeCell
    · decide +kernel
    · exact part_pjmb
  · apply takeCell
    · decide +kernel
    · exact part_pjmc
  · apply takeCell
    · decide +kernel
    · exact part_pjmd
  · apply takeCell
    · decide +kernel
    · exact part_pjme
  · apply takeCell
    · decide +kernel
    · exact part_pjmf
  · apply takeCell
    · decide +kernel
    · exact part_pjmg
  · apply takeCell
    · decide +kernel
    · exact part_pjmh
  · apply takeCell
    · decide +kernel
    · exact part_pjmi
  · apply takeCell
    · decide +kernel
    · exact part_pjmj
  · apply takeCell
    · decide +kernel
    · exact part_pjmk
  · apply takeCell
    · decide +kernel
    · exact part_pjml
  · apply takeCell
    · decide +kernel
    · exact part_pjmm
  · apply takeCell
    · decide +kernel
    · exact part_pjmn
  · apply takeCell
    · decide +kernel
    · exact part_pjmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjmq
  · decide +kernel
  · decide +kernel

theorem part_pjn : scan (.fork initial deck) 15 f_pjn 3 1405 1603 = true := by decide +kernel
theorem part_pjob : scan (.fork initial deck) 14 f_pjob 4 2505 16041 = true := by decide +kernel
theorem part_pjoc : scan (.fork initial deck) 14 f_pjoc 4 3505 16042 = true := by decide +kernel
theorem part_pjod : scan (.fork initial deck) 14 f_pjod 4 4505 16043 = true := by decide +kernel
theorem part_pjog : scan (.fork initial deck) 14 f_pjog 4 7505 16046 = true := by decide +kernel
theorem part_pjoj : scan (.fork initial deck) 14 f_pjoj 4 10505 16049 = true := by decide +kernel
theorem part_pjok : scan (.fork initial deck) 14 f_pjok 4 11505 16050 = true := by decide +kernel
theorem part_pjol : scan (.fork initial deck) 14 f_pjol 4 12505 16051 = true := by decide +kernel
theorem part_pjoq : scan (.fork initial deck) 14 f_pjoq 4 17505 16056 = true := by decide +kernel
theorem part_pjos : scan (.fork initial deck) 14 f_pjos 4 19505 16058 = true := by decide +kernel
theorem part_pjo : scan (.fork initial deck) 15 f_pjo 3 1505 1604 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjob
  · apply takeCell
    · decide +kernel
    · exact part_pjoc
  · apply takeCell
    · decide +kernel
    · exact part_pjod
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjoj
  · apply takeCell
    · decide +kernel
    · exact part_pjok
  · apply takeCell
    · decide +kernel
    · exact part_pjol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pjos

theorem part_pj : scan (.fork initial deck) 16 f_pj 2 105 159 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pja
  · apply takeCell
    · decide +kernel
    · exact part_pjb
  · apply takeCell
    · decide +kernel
    · exact part_pjc
  · apply takeCell
    · decide +kernel
    · exact part_pjd
  · apply takeCell
    · decide +kernel
    · exact part_pje
  · apply takeCell
    · decide +kernel
    · exact part_pjf
  · apply takeCell
    · decide +kernel
    · exact part_pjg
  · apply takeCell
    · decide +kernel
    · exact part_pjh
  · apply takeCell
    · decide +kernel
    · exact part_pji
  · apply takeCell
    · decide +kernel
    · exact part_pjj
  · apply takeCell
    · decide +kernel
    · exact part_pjk
  · apply takeCell
    · decide +kernel
    · exact part_pjl
  · apply takeCell
    · decide +kernel
    · exact part_pjm
  · apply takeCell
    · decide +kernel
    · exact part_pjn
  · apply takeCell
    · decide +kernel
    · exact part_pjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pkjg : scan (.fork initial deck) 14 f_pkjg 4 7015 16096 = true := by decide +kernel
theorem part_pkjibd : scan (.fork initial deck) 12 f_pkjibd 6 319015 1609813 = true := by decide +kernel
theorem part_pkjibf : scan (.fork initial deck) 12 f_pkjibf 6 519015 1609815 = true := by decide +kernel
theorem part_pkjibg : scan (.fork initial deck) 12 f_pkjibg 6 619015 1609816 = true := by decide +kernel
theorem part_pkjib : scan (.fork initial deck) 13 f_pkjib 5 19015 160981 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkjibd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkjibf
  · apply takeCell
    · decide +kernel
    · exact part_pkjibg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pkji : scan (.fork initial deck) 14 f_pkji 4 9015 16098 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkjib
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pkjj : scan (.fork initial deck) 14 f_pkjj 4 10015 16099 = true := by decide +kernel
theorem part_pkjk : scan (.fork initial deck) 14 f_pkjk 4 11015 16100 = true := by decide +kernel
theorem part_pkjn : scan (.fork initial deck) 14 f_pkjn 4 14015 16103 = true := by decide +kernel
theorem part_pkjo : scan (.fork initial deck) 14 f_pkjo 4 15015 16104 = true := by decide +kernel
theorem part_pkj : scan (.fork initial deck) 15 f_pkj 3 1015 1609 = true := by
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
    · exact part_pkjg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkji
  · apply takeCell
    · decide +kernel
    · exact part_pkjj
  · apply takeCell
    · decide +kernel
    · exact part_pkjk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkjn
  · apply takeCell
    · decide +kernel
    · exact part_pkjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pkqa : scan (.fork initial deck) 14 f_pkqa 4 1715 16160 = true := by decide +kernel
theorem part_pkqe : scan (.fork initial deck) 14 f_pkqe 4 5715 16164 = true := by decide +kernel
theorem part_pkqf : scan (.fork initial deck) 14 f_pkqf 4 6715 16165 = true := by decide +kernel
theorem part_pkqi : scan (.fork initial deck) 14 f_pkqi 4 9715 16168 = true := by decide +kernel
theorem part_pkqn : scan (.fork initial deck) 14 f_pkqn 4 14715 16173 = true := by decide +kernel
theorem part_pkqp : scan (.fork initial deck) 14 f_pkqp 4 16715 16175 = true := by decide +kernel
theorem part_pkqr : scan (.fork initial deck) 14 f_pkqr 4 18715 16177 = true := by decide +kernel
theorem part_pkq : scan (.fork initial deck) 15 f_pkq 3 1715 1616 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pkqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkqe
  · apply takeCell
    · decide +kernel
    · exact part_pkqf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkqn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkqp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkqr
  · decide +kernel

theorem part_pkra : scan (.fork initial deck) 14 f_pkra 4 1815 16170 = true := by decide +kernel
theorem part_pkre : scan (.fork initial deck) 14 f_pkre 4 5815 16174 = true := by decide +kernel
theorem part_pkrh : scan (.fork initial deck) 14 f_pkrh 4 8815 16177 = true := by decide +kernel
theorem part_pkri : scan (.fork initial deck) 14 f_pkri 4 9815 16178 = true := by decide +kernel
theorem part_pkrk : scan (.fork initial deck) 14 f_pkrk 4 11815 16180 = true := by decide +kernel
theorem part_pkrn : scan (.fork initial deck) 14 f_pkrn 4 14815 16183 = true := by decide +kernel
theorem part_pkrp : scan (.fork initial deck) 14 f_pkrp 4 16815 16185 = true := by decide +kernel
theorem part_pkrq : scan (.fork initial deck) 14 f_pkrq 4 17815 16186 = true := by decide +kernel
theorem part_pkrr : scan (.fork initial deck) 14 f_pkrr 4 18815 16187 = true := by decide +kernel
theorem part_pkr : scan (.fork initial deck) 15 f_pkr 3 1815 1617 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pkra
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkre
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkrh
  · apply takeCell
    · decide +kernel
    · exact part_pkri
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkrk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkrn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkrp
  · apply takeCell
    · decide +kernel
    · exact part_pkrq
  · apply takeCell
    · decide +kernel
    · exact part_pkrr
  · decide +kernel

theorem part_pks : scan (.fork initial deck) 15 f_pks 3 1915 1618 = true := by decide +kernel
theorem part_pk : scan (.fork initial deck) 16 f_pk 2 115 160 = true := by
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
    · exact part_pkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pkq
  · apply takeCell
    · decide +kernel
    · exact part_pkr
  · apply takeCell
    · decide +kernel
    · exact part_pks

theorem part_plaa : scan (.fork initial deck) 14 f_plaa 4 125 16100 = true := by decide +kernel
theorem part_plac : scan (.fork initial deck) 14 f_plac 4 2125 16102 = true := by decide +kernel
theorem part_plad : scan (.fork initial deck) 14 f_plad 4 3125 16103 = true := by decide +kernel
theorem part_pla : scan (.fork initial deck) 15 f_pla 3 125 1610 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_plaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plac
  · apply takeCell
    · decide +kernel
    · exact part_plad
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_plbf : scan (.fork initial deck) 14 f_plbf 4 5225 16115 = true := by decide +kernel
theorem part_plbh : scan (.fork initial deck) 14 f_plbh 4 7225 16117 = true := by decide +kernel
theorem part_plbj : scan (.fork initial deck) 14 f_plbj 4 9225 16119 = true := by decide +kernel
theorem part_plbk : scan (.fork initial deck) 14 f_plbk 4 10225 16120 = true := by decide +kernel
theorem part_plbl : scan (.fork initial deck) 14 f_plbl 4 11225 16121 = true := by decide +kernel
theorem part_plbm : scan (.fork initial deck) 14 f_plbm 4 12225 16122 = true := by decide +kernel
theorem part_plbn : scan (.fork initial deck) 14 f_plbn 4 13225 16123 = true := by decide +kernel
theorem part_plbo : scan (.fork initial deck) 14 f_plbo 4 14225 16124 = true := by decide +kernel
theorem part_plbp : scan (.fork initial deck) 14 f_plbp 4 15225 16125 = true := by decide +kernel
theorem part_plb : scan (.fork initial deck) 15 f_plb 3 225 1611 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plbf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plbj
  · apply takeCell
    · decide +kernel
    · exact part_plbk
  · apply takeCell
    · decide +kernel
    · exact part_plbl
  · apply takeCell
    · decide +kernel
    · exact part_plbm
  · apply takeCell
    · decide +kernel
    · exact part_plbn
  · apply takeCell
    · decide +kernel
    · exact part_plbo
  · apply takeCell
    · decide +kernel
    · exact part_plbp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_plc : scan (.fork initial deck) 15 f_plc 3 325 1612 = true := by decide +kernel
theorem part_pldh : scan (.fork initial deck) 14 f_pldh 4 7425 16137 = true := by decide +kernel
theorem part_pldj : scan (.fork initial deck) 14 f_pldj 4 9425 16139 = true := by decide +kernel
theorem part_pldl : scan (.fork initial deck) 14 f_pldl 4 11425 16141 = true := by decide +kernel
theorem part_pldm : scan (.fork initial deck) 14 f_pldm 4 12425 16142 = true := by decide +kernel
theorem part_pld : scan (.fork initial deck) 15 f_pld 3 425 1613 = true := by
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
    · exact part_pldh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pldj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pldl
  · apply takeCell
    · decide +kernel
    · exact part_pldm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ple : scan (.fork initial deck) 15 f_ple 3 525 1614 = true := by decide +kernel
theorem part_plfi : scan (.fork initial deck) 14 f_plfi 4 8625 16158 = true := by decide +kernel
theorem part_plfj : scan (.fork initial deck) 14 f_plfj 4 9625 16159 = true := by decide +kernel
theorem part_plfl : scan (.fork initial deck) 14 f_plfl 4 11625 16161 = true := by decide +kernel
theorem part_plfm : scan (.fork initial deck) 14 f_plfm 4 12625 16162 = true := by decide +kernel
theorem part_plfn : scan (.fork initial deck) 14 f_plfn 4 13625 16163 = true := by decide +kernel
theorem part_plfp : scan (.fork initial deck) 14 f_plfp 4 15625 16165 = true := by decide +kernel
theorem part_plfr : scan (.fork initial deck) 14 f_plfr 4 17625 16167 = true := by decide +kernel
theorem part_plfs : scan (.fork initial deck) 14 f_plfs 4 18625 16168 = true := by decide +kernel
theorem part_plf : scan (.fork initial deck) 15 f_plf 3 625 1615 = true := by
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
    · exact part_plfi
  · apply takeCell
    · decide +kernel
    · exact part_plfj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plfl
  · apply takeCell
    · decide +kernel
    · exact part_plfm
  · apply takeCell
    · decide +kernel
    · exact part_plfn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plfp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plfr
  · apply takeCell
    · decide +kernel
    · exact part_plfs

theorem part_plga : scan (.fork initial deck) 14 f_plga 4 725 16160 = true := by decide +kernel
theorem part_plgb : scan (.fork initial deck) 14 f_plgb 4 1725 16161 = true := by decide +kernel
theorem part_plgg : scan (.fork initial deck) 14 f_plgg 4 6725 16166 = true := by decide +kernel
theorem part_plgi : scan (.fork initial deck) 14 f_plgi 4 8725 16168 = true := by decide +kernel
theorem part_plg : scan (.fork initial deck) 15 f_plg 3 725 1616 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_plga
  · apply takeCell
    · decide +kernel
    · exact part_plgb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_plh : scan (.fork initial deck) 15 f_plh 3 825 1617 = true := by decide +kernel
theorem part_pli : scan (.fork initial deck) 15 f_pli 3 925 1618 = true := by decide +kernel
theorem part_pljj : scan (.fork initial deck) 14 f_pljj 4 10025 16199 = true := by decide +kernel
theorem part_pljm : scan (.fork initial deck) 14 f_pljm 4 13025 16202 = true := by decide +kernel
theorem part_pljn : scan (.fork initial deck) 14 f_pljn 4 14025 16203 = true := by decide +kernel
theorem part_pljp : scan (.fork initial deck) 14 f_pljp 4 16025 16205 = true := by decide +kernel
theorem part_pljr : scan (.fork initial deck) 14 f_pljr 4 18025 16207 = true := by decide +kernel
theorem part_pljs : scan (.fork initial deck) 14 f_pljs 4 19025 16208 = true := by decide +kernel
theorem part_plj : scan (.fork initial deck) 15 f_plj 3 1025 1619 = true := by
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
    · exact part_pljj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pljm
  · apply takeCell
    · decide +kernel
    · exact part_pljn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pljp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pljr
  · apply takeCell
    · decide +kernel
    · exact part_pljs

theorem part_plka : scan (.fork initial deck) 14 f_plka 4 1125 16200 = true := by decide +kernel
theorem part_plkb : scan (.fork initial deck) 14 f_plkb 4 2125 16201 = true := by decide +kernel
theorem part_plkc : scan (.fork initial deck) 14 f_plkc 4 3125 16202 = true := by decide +kernel
theorem part_plkd : scan (.fork initial deck) 14 f_plkd 4 4125 16203 = true := by decide +kernel
theorem part_plke : scan (.fork initial deck) 14 f_plke 4 5125 16204 = true := by decide +kernel
theorem part_plkf : scan (.fork initial deck) 14 f_plkf 4 6125 16205 = true := by decide +kernel
theorem part_plkgc : scan (.fork initial deck) 13 f_plkgc 5 27125 162062 = true := by decide +kernel
theorem part_plkgi : scan (.fork initial deck) 13 f_plkgi 5 87125 162068 = true := by decide +kernel
theorem part_plkgk : scan (.fork initial deck) 13 f_plkgk 5 107125 162070 = true := by decide +kernel
theorem part_plkgl : scan (.fork initial deck) 13 f_plkgl 5 117125 162071 = true := by decide +kernel
theorem part_plkgm : scan (.fork initial deck) 13 f_plkgm 5 127125 162072 = true := by decide +kernel
theorem part_plkg : scan (.fork initial deck) 14 f_plkg 4 7125 16206 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plkgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plkgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plkgk
  · apply takeCell
    · decide +kernel
    · exact part_plkgl
  · apply takeCell
    · decide +kernel
    · exact part_plkgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_plki : scan (.fork initial deck) 14 f_plki 4 9125 16208 = true := by decide +kernel
theorem part_plkj : scan (.fork initial deck) 14 f_plkj 4 10125 16209 = true := by decide +kernel
theorem part_plkk : scan (.fork initial deck) 14 f_plkk 4 11125 16210 = true := by decide +kernel
theorem part_plkl : scan (.fork initial deck) 14 f_plkl 4 12125 16211 = true := by decide +kernel
theorem part_plkm : scan (.fork initial deck) 14 f_plkm 4 13125 16212 = true := by decide +kernel
theorem part_plk : scan (.fork initial deck) 15 f_plk 3 1125 1620 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_plka
  · apply takeCell
    · decide +kernel
    · exact part_plkb
  · apply takeCell
    · decide +kernel
    · exact part_plkc
  · apply takeCell
    · decide +kernel
    · exact part_plkd
  · apply takeCell
    · decide +kernel
    · exact part_plke
  · apply takeCell
    · decide +kernel
    · exact part_plkf
  · apply takeCell
    · decide +kernel
    · exact part_plkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plki
  · apply takeCell
    · decide +kernel
    · exact part_plkj
  · apply takeCell
    · decide +kernel
    · exact part_plkk
  · apply takeCell
    · decide +kernel
    · exact part_plkl
  · apply takeCell
    · decide +kernel
    · exact part_plkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pll : scan (.fork initial deck) 15 f_pll 3 1225 1621 = true := by decide +kernel
theorem part_plmb : scan (.fork initial deck) 14 f_plmb 4 2325 16221 = true := by decide +kernel
theorem part_plmc : scan (.fork initial deck) 14 f_plmc 4 3325 16222 = true := by decide +kernel
theorem part_plmd : scan (.fork initial deck) 14 f_plmd 4 4325 16223 = true := by decide +kernel
theorem part_plmg : scan (.fork initial deck) 14 f_plmg 4 7325 16226 = true := by decide +kernel
theorem part_plmh : scan (.fork initial deck) 14 f_plmh 4 8325 16227 = true := by decide +kernel
theorem part_plmi : scan (.fork initial deck) 14 f_plmi 4 9325 16228 = true := by decide +kernel
theorem part_plmj : scan (.fork initial deck) 14 f_plmj 4 10325 16229 = true := by decide +kernel
theorem part_plmk : scan (.fork initial deck) 14 f_plmk 4 11325 16230 = true := by decide +kernel
theorem part_plml : scan (.fork initial deck) 14 f_plml 4 12325 16231 = true := by decide +kernel
theorem part_plmm : scan (.fork initial deck) 14 f_plmm 4 13325 16232 = true := by decide +kernel
theorem part_plm : scan (.fork initial deck) 15 f_plm 3 1325 1622 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plmb
  · apply takeCell
    · decide +kernel
    · exact part_plmc
  · apply takeCell
    · decide +kernel
    · exact part_plmd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plmg
  · apply takeCell
    · decide +kernel
    · exact part_plmh
  · apply takeCell
    · decide +kernel
    · exact part_plmi
  · apply takeCell
    · decide +kernel
    · exact part_plmj
  · apply takeCell
    · decide +kernel
    · exact part_plmk
  · apply takeCell
    · decide +kernel
    · exact part_plml
  · apply takeCell
    · decide +kernel
    · exact part_plmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_plnj : scan (.fork initial deck) 14 f_plnj 4 10425 16239 = true := by decide +kernel
theorem part_plnr : scan (.fork initial deck) 14 f_plnr 4 18425 16247 = true := by decide +kernel
theorem part_pln : scan (.fork initial deck) 15 f_pln 3 1425 1623 = true := by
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
    · exact part_plnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plnr
  · decide +kernel

theorem part_ploa : scan (.fork initial deck) 14 f_ploa 4 1525 16240 = true := by decide +kernel
theorem part_plob : scan (.fork initial deck) 14 f_plob 4 2525 16241 = true := by decide +kernel
theorem part_ploc : scan (.fork initial deck) 14 f_ploc 4 3525 16242 = true := by decide +kernel
theorem part_plod : scan (.fork initial deck) 14 f_plod 4 4525 16243 = true := by decide +kernel
theorem part_ploe : scan (.fork initial deck) 14 f_ploe 4 5525 16244 = true := by decide +kernel
theorem part_plog : scan (.fork initial deck) 14 f_plog 4 7525 16246 = true := by decide +kernel
theorem part_ploh : scan (.fork initial deck) 14 f_ploh 4 8525 16247 = true := by decide +kernel
theorem part_ploi : scan (.fork initial deck) 14 f_ploi 4 9525 16248 = true := by decide +kernel
theorem part_ploj : scan (.fork initial deck) 14 f_ploj 4 10525 16249 = true := by decide +kernel
theorem part_plok : scan (.fork initial deck) 14 f_plok 4 11525 16250 = true := by decide +kernel
theorem part_plol : scan (.fork initial deck) 14 f_plol 4 12525 16251 = true := by decide +kernel
theorem part_plom : scan (.fork initial deck) 14 f_plom 4 13525 16252 = true := by decide +kernel
theorem part_plon : scan (.fork initial deck) 14 f_plon 4 14525 16253 = true := by decide +kernel
theorem part_ploo : scan (.fork initial deck) 14 f_ploo 4 15525 16254 = true := by decide +kernel
theorem part_ploq : scan (.fork initial deck) 14 f_ploq 4 17525 16256 = true := by decide +kernel
theorem part_plor : scan (.fork initial deck) 14 f_plor 4 18525 16257 = true := by decide +kernel
theorem part_plo : scan (.fork initial deck) 15 f_plo 3 1525 1624 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ploa
  · apply takeCell
    · decide +kernel
    · exact part_plob
  · apply takeCell
    · decide +kernel
    · exact part_ploc
  · apply takeCell
    · decide +kernel
    · exact part_plod
  · apply takeCell
    · decide +kernel
    · exact part_ploe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plog
  · apply takeCell
    · decide +kernel
    · exact part_ploh
  · apply takeCell
    · decide +kernel
    · exact part_ploi
  · apply takeCell
    · decide +kernel
    · exact part_ploj
  · apply takeCell
    · decide +kernel
    · exact part_plok
  · apply takeCell
    · decide +kernel
    · exact part_plol
  · apply takeCell
    · decide +kernel
    · exact part_plom
  · apply takeCell
    · decide +kernel
    · exact part_plon
  · apply takeCell
    · decide +kernel
    · exact part_ploo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ploq
  · apply takeCell
    · decide +kernel
    · exact part_plor
  · decide +kernel

theorem part_plq : scan (.fork initial deck) 15 f_plq 3 1725 1626 = true := by decide +kernel
theorem part_pl : scan (.fork initial deck) 16 f_pl 2 125 161 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pla
  · apply takeCell
    · decide +kernel
    · exact part_plb
  · apply takeCell
    · decide +kernel
    · exact part_plc
  · apply takeCell
    · decide +kernel
    · exact part_pld
  · apply takeCell
    · decide +kernel
    · exact part_ple
  · apply takeCell
    · decide +kernel
    · exact part_plf
  · apply takeCell
    · decide +kernel
    · exact part_plg
  · apply takeCell
    · decide +kernel
    · exact part_plh
  · apply takeCell
    · decide +kernel
    · exact part_pli
  · apply takeCell
    · decide +kernel
    · exact part_plj
  · apply takeCell
    · decide +kernel
    · exact part_plk
  · apply takeCell
    · decide +kernel
    · exact part_pll
  · apply takeCell
    · decide +kernel
    · exact part_plm
  · apply takeCell
    · decide +kernel
    · exact part_pln
  · apply takeCell
    · decide +kernel
    · exact part_plo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_plq
  · decide +kernel
  · decide +kernel

theorem part_pmjd : scan (.fork initial deck) 14 f_pmjd 4 4035 16293 = true := by decide +kernel
theorem part_pmjf : scan (.fork initial deck) 14 f_pmjf 4 6035 16295 = true := by decide +kernel
theorem part_pmjg : scan (.fork initial deck) 14 f_pmjg 4 7035 16296 = true := by decide +kernel
theorem part_pmjj : scan (.fork initial deck) 14 f_pmjj 4 10035 16299 = true := by decide +kernel
theorem part_pmjk : scan (.fork initial deck) 14 f_pmjk 4 11035 16300 = true := by decide +kernel
theorem part_pmjl : scan (.fork initial deck) 14 f_pmjl 4 12035 16301 = true := by decide +kernel
theorem part_pmjm : scan (.fork initial deck) 14 f_pmjm 4 13035 16302 = true := by decide +kernel
theorem part_pmjn : scan (.fork initial deck) 14 f_pmjn 4 14035 16303 = true := by decide +kernel
theorem part_pmjo : scan (.fork initial deck) 14 f_pmjo 4 15035 16304 = true := by decide +kernel
theorem part_pmjp : scan (.fork initial deck) 14 f_pmjp 4 16035 16305 = true := by decide +kernel
theorem part_pmjq : scan (.fork initial deck) 14 f_pmjq 4 17035 16306 = true := by decide +kernel
theorem part_pmjs : scan (.fork initial deck) 14 f_pmjs 4 19035 16308 = true := by decide +kernel
theorem part_pmj : scan (.fork initial deck) 15 f_pmj 3 1035 1629 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pmjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pmjf
  · apply takeCell
    · decide +kernel
    · exact part_pmjg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pmjj
  · apply takeCell
    · decide +kernel
    · exact part_pmjk
  · apply takeCell
    · decide +kernel
    · exact part_pmjl
  · apply takeCell
    · decide +kernel
    · exact part_pmjm
  · apply takeCell
    · decide +kernel
    · exact part_pmjn
  · apply takeCell
    · decide +kernel
    · exact part_pmjo
  · apply takeCell
    · decide +kernel
    · exact part_pmjp
  · apply takeCell
    · decide +kernel
    · exact part_pmjq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pmjs

theorem part_pms : scan (.fork initial deck) 15 f_pms 3 1935 1638 = true := by decide +kernel
theorem part_pm : scan (.fork initial deck) 16 f_pm 2 135 162 = true := by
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
    · exact part_pmj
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
    · exact part_pms

theorem part_pna : scan (.fork initial deck) 15 f_pna 3 145 1630 = true := by decide +kernel
theorem part_pnbf : scan (.fork initial deck) 14 f_pnbf 4 5245 16315 = true := by decide +kernel
theorem part_pnbg : scan (.fork initial deck) 14 f_pnbg 4 6245 16316 = true := by decide +kernel
theorem part_pnbi : scan (.fork initial deck) 14 f_pnbi 4 8245 16318 = true := by decide +kernel
theorem part_pnbj : scan (.fork initial deck) 14 f_pnbj 4 9245 16319 = true := by decide +kernel
theorem part_pnbk : scan (.fork initial deck) 14 f_pnbk 4 10245 16320 = true := by decide +kernel
theorem part_pnbo : scan (.fork initial deck) 14 f_pnbo 4 14245 16324 = true := by decide +kernel
theorem part_pnbr : scan (.fork initial deck) 14 f_pnbr 4 17245 16327 = true := by decide +kernel
theorem part_pnb : scan (.fork initial deck) 15 f_pnb 3 245 1631 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnbf
  · apply takeCell
    · decide +kernel
    · exact part_pnbg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnbi
  · apply takeCell
    · decide +kernel
    · exact part_pnbj
  · apply takeCell
    · decide +kernel
    · exact part_pnbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnbo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnbr
  · decide +kernel

theorem part_pnc : scan (.fork initial deck) 15 f_pnc 3 345 1632 = true := by decide +kernel
theorem part_pndf : scan (.fork initial deck) 14 f_pndf 4 5445 16335 = true := by decide +kernel
theorem part_pndh : scan (.fork initial deck) 14 f_pndh 4 7445 16337 = true := by decide +kernel
theorem part_pndn : scan (.fork initial deck) 14 f_pndn 4 13445 16343 = true := by decide +kernel
theorem part_pndo : scan (.fork initial deck) 14 f_pndo 4 14445 16344 = true := by decide +kernel
theorem part_pndq : scan (.fork initial deck) 14 f_pndq 4 16445 16346 = true := by decide +kernel
theorem part_pndrmn : scan (.fork initial deck) 12 f_pndrmn 6 1437445 1634833 = true := by decide +kernel
theorem part_pndrmp : scan (.fork initial deck) 12 f_pndrmp 6 1637445 1634835 = true := by decide +kernel
theorem part_pndrm : scan (.fork initial deck) 13 f_pndrm 5 137445 163482 = true := by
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
    · exact part_pndrmn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pndrmp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pndr : scan (.fork initial deck) 14 f_pndr 4 17445 16347 = true := by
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
    · exact part_pndrm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pnds : scan (.fork initial deck) 14 f_pnds 4 18445 16348 = true := by decide +kernel
theorem part_pnd : scan (.fork initial deck) 15 f_pnd 3 445 1633 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pndf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pndh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pndn
  · apply takeCell
    · decide +kernel
    · exact part_pndo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pndq
  · apply takeCell
    · decide +kernel
    · exact part_pndr
  · apply takeCell
    · decide +kernel
    · exact part_pnds

theorem part_pne : scan (.fork initial deck) 15 f_pne 3 545 1634 = true := by decide +kernel
theorem part_pnf : scan (.fork initial deck) 15 f_pnf 3 645 1635 = true := by decide +kernel
theorem part_png : scan (.fork initial deck) 15 f_png 3 745 1636 = true := by decide +kernel
theorem part_pnhj : scan (.fork initial deck) 14 f_pnhj 4 9845 16379 = true := by decide +kernel
theorem part_pnhl : scan (.fork initial deck) 14 f_pnhl 4 11845 16381 = true := by decide +kernel
theorem part_pnhm : scan (.fork initial deck) 14 f_pnhm 4 12845 16382 = true := by decide +kernel
theorem part_pnhn : scan (.fork initial deck) 14 f_pnhn 4 13845 16383 = true := by decide +kernel
theorem part_pnhp : scan (.fork initial deck) 14 f_pnhp 4 15845 16385 = true := by decide +kernel
theorem part_pnhq : scan (.fork initial deck) 14 f_pnhq 4 16845 16386 = true := by decide +kernel
theorem part_pnhr : scan (.fork initial deck) 14 f_pnhr 4 17845 16387 = true := by decide +kernel
theorem part_pnhs : scan (.fork initial deck) 14 f_pnhs 4 18845 16388 = true := by decide +kernel
theorem part_pnh : scan (.fork initial deck) 15 f_pnh 3 845 1637 = true := by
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
    · exact part_pnhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnhl
  · apply takeCell
    · decide +kernel
    · exact part_pnhm
  · apply takeCell
    · decide +kernel
    · exact part_pnhn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnhp
  · apply takeCell
    · decide +kernel
    · exact part_pnhq
  · apply takeCell
    · decide +kernel
    · exact part_pnhr
  · apply takeCell
    · decide +kernel
    · exact part_pnhs

theorem part_pni : scan (.fork initial deck) 15 f_pni 3 945 1638 = true := by decide +kernel
theorem part_pnjj : scan (.fork initial deck) 14 f_pnjj 4 10045 16399 = true := by decide +kernel
theorem part_pnjl : scan (.fork initial deck) 14 f_pnjl 4 12045 16401 = true := by decide +kernel
theorem part_pnjn : scan (.fork initial deck) 14 f_pnjn 4 14045 16403 = true := by decide +kernel
theorem part_pnjo : scan (.fork initial deck) 14 f_pnjo 4 15045 16404 = true := by decide +kernel
theorem part_pnjp : scan (.fork initial deck) 14 f_pnjp 4 16045 16405 = true := by decide +kernel
theorem part_pnjr : scan (.fork initial deck) 14 f_pnjr 4 18045 16407 = true := by decide +kernel
theorem part_pnj : scan (.fork initial deck) 15 f_pnj 3 1045 1639 = true := by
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
    · exact part_pnjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnjl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnjn
  · apply takeCell
    · decide +kernel
    · exact part_pnjo
  · apply takeCell
    · decide +kernel
    · exact part_pnjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnjr
  · decide +kernel

theorem part_pnkc : scan (.fork initial deck) 14 f_pnkc 4 3145 16402 = true := by decide +kernel
theorem part_pnkd : scan (.fork initial deck) 14 f_pnkd 4 4145 16403 = true := by decide +kernel
theorem part_pnke : scan (.fork initial deck) 14 f_pnke 4 5145 16404 = true := by decide +kernel
theorem part_pnkg : scan (.fork initial deck) 14 f_pnkg 4 7145 16406 = true := by decide +kernel
theorem part_pnki : scan (.fork initial deck) 14 f_pnki 4 9145 16408 = true := by decide +kernel
theorem part_pnkj : scan (.fork initial deck) 14 f_pnkj 4 10145 16409 = true := by decide +kernel
theorem part_pnkl : scan (.fork initial deck) 14 f_pnkl 4 12145 16411 = true := by decide +kernel
theorem part_pnk : scan (.fork initial deck) 15 f_pnk 3 1145 1640 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnkc
  · apply takeCell
    · decide +kernel
    · exact part_pnkd
  · apply takeCell
    · decide +kernel
    · exact part_pnke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnki
  · apply takeCell
    · decide +kernel
    · exact part_pnkj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnkl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pnl : scan (.fork initial deck) 15 f_pnl 3 1245 1641 = true := by decide +kernel
theorem part_pnmd : scan (.fork initial deck) 14 f_pnmd 4 4345 16423 = true := by decide +kernel
theorem part_pnme : scan (.fork initial deck) 14 f_pnme 4 5345 16424 = true := by decide +kernel
theorem part_pnmf : scan (.fork initial deck) 14 f_pnmf 4 6345 16425 = true := by decide +kernel
theorem part_pnmg : scan (.fork initial deck) 14 f_pnmg 4 7345 16426 = true := by decide +kernel
theorem part_pnmh : scan (.fork initial deck) 14 f_pnmh 4 8345 16427 = true := by decide +kernel
theorem part_pnmi : scan (.fork initial deck) 14 f_pnmi 4 9345 16428 = true := by decide +kernel
theorem part_pnmk : scan (.fork initial deck) 14 f_pnmk 4 11345 16430 = true := by decide +kernel
theorem part_pnm : scan (.fork initial deck) 15 f_pnm 3 1345 1642 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnmd
  · apply takeCell
    · decide +kernel
    · exact part_pnme
  · apply takeCell
    · decide +kernel
    · exact part_pnmf
  · apply takeCell
    · decide +kernel
    · exact part_pnmg
  · apply takeCell
    · decide +kernel
    · exact part_pnmh
  · apply takeCell
    · decide +kernel
    · exact part_pnmi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pnn : scan (.fork initial deck) 15 f_pnn 3 1445 1643 = true := by decide +kernel
theorem part_pnoa : scan (.fork initial deck) 14 f_pnoa 4 1545 16440 = true := by decide +kernel
theorem part_pnob : scan (.fork initial deck) 14 f_pnob 4 2545 16441 = true := by decide +kernel
theorem part_pnoe : scan (.fork initial deck) 14 f_pnoe 4 5545 16444 = true := by decide +kernel
theorem part_pnoj : scan (.fork initial deck) 14 f_pnoj 4 10545 16449 = true := by decide +kernel
theorem part_pnok : scan (.fork initial deck) 14 f_pnok 4 11545 16450 = true := by decide +kernel
theorem part_pnoo : scan (.fork initial deck) 14 f_pnoo 4 15545 16454 = true := by decide +kernel
theorem part_pno : scan (.fork initial deck) 15 f_pno 3 1545 1644 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pnoa
  · apply takeCell
    · decide +kernel
    · exact part_pnob
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnoe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnoj
  · apply takeCell
    · decide +kernel
    · exact part_pnok
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pnp : scan (.fork initial deck) 15 f_pnp 3 1645 1645 = true := by decide +kernel
theorem part_pnq : scan (.fork initial deck) 15 f_pnq 3 1745 1646 = true := by decide +kernel
theorem part_pnr : scan (.fork initial deck) 15 f_pnr 3 1845 1647 = true := by decide +kernel
theorem part_pnsb : scan (.fork initial deck) 14 f_pnsb 4 2945 16481 = true := by decide +kernel
theorem part_pnsj : scan (.fork initial deck) 14 f_pnsj 4 10945 16489 = true := by decide +kernel
theorem part_pnsk : scan (.fork initial deck) 14 f_pnsk 4 11945 16490 = true := by decide +kernel
theorem part_pnso : scan (.fork initial deck) 14 f_pnso 4 15945 16494 = true := by decide +kernel
theorem part_pns : scan (.fork initial deck) 15 f_pns 3 1945 1648 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnsb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnsj
  · apply takeCell
    · decide +kernel
    · exact part_pnsk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_pnso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_pn : scan (.fork initial deck) 16 f_pn 2 145 163 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pna
  · apply takeCell
    · decide +kernel
    · exact part_pnb
  · apply takeCell
    · decide +kernel
    · exact part_pnc
  · apply takeCell
    · decide +kernel
    · exact part_pnd
  · apply takeCell
    · decide +kernel
    · exact part_pne
  · apply takeCell
    · decide +kernel
    · exact part_pnf
  · apply takeCell
    · decide +kernel
    · exact part_png
  · apply takeCell
    · decide +kernel
    · exact part_pnh
  · apply takeCell
    · decide +kernel
    · exact part_pni
  · apply takeCell
    · decide +kernel
    · exact part_pnj
  · apply takeCell
    · decide +kernel
    · exact part_pnk
  · apply takeCell
    · decide +kernel
    · exact part_pnl
  · apply takeCell
    · decide +kernel
    · exact part_pnm
  · apply takeCell
    · decide +kernel
    · exact part_pnn
  · apply takeCell
    · decide +kernel
    · exact part_pno
  · apply takeCell
    · decide +kernel
    · exact part_pnp
  · apply takeCell
    · decide +kernel
    · exact part_pnq
  · apply takeCell
    · decide +kernel
    · exact part_pnr
  · apply takeCell
    · decide +kernel
    · exact part_pns

theorem part_p : scan (.fork initial deck) 17 f_p 1 15 15 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_pa
  · apply takeCell
    · decide +kernel
    · exact part_pb
  · apply takeCell
    · decide +kernel
    · exact part_pc
  · apply takeCell
    · decide +kernel
    · exact part_pd
  · apply takeCell
    · decide +kernel
    · exact part_pe
  · apply takeCell
    · decide +kernel
    · exact part_pf
  · apply takeCell
    · decide +kernel
    · exact part_pg
  · apply takeCell
    · decide +kernel
    · exact part_ph
  · apply takeCell
    · decide +kernel
    · exact part_pi
  · apply takeCell
    · decide +kernel
    · exact part_pj
  · apply takeCell
    · decide +kernel
    · exact part_pk
  · apply takeCell
    · decide +kernel
    · exact part_pl
  · apply takeCell
    · decide +kernel
    · exact part_pm
  · apply takeCell
    · decide +kernel
    · exact part_pn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end FourPhase.Prefix.Exacts
