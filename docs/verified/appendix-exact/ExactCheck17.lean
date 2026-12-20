import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_rab : scan (.fork initial deck) 15 f_rab 3 117 1701 = true := by decide +kernel
theorem part_rac : scan (.fork initial deck) 15 f_rac 3 217 1702 = true := by decide +kernel
theorem part_rad : scan (.fork initial deck) 15 f_rad 3 317 1703 = true := by decide +kernel
theorem part_rae : scan (.fork initial deck) 15 f_rae 3 417 1704 = true := by decide +kernel
theorem part_rafa : scan (.fork initial deck) 14 f_rafa 4 517 17050 = true := by decide +kernel
theorem part_rafb : scan (.fork initial deck) 14 f_rafb 4 1517 17051 = true := by decide +kernel
theorem part_rafe : scan (.fork initial deck) 14 f_rafe 4 4517 17054 = true := by decide +kernel
theorem part_raff : scan (.fork initial deck) 14 f_raff 4 5517 17055 = true := by decide +kernel
theorem part_rafi : scan (.fork initial deck) 14 f_rafi 4 8517 17058 = true := by decide +kernel
theorem part_rafj : scan (.fork initial deck) 14 f_rafj 4 9517 17059 = true := by decide +kernel
theorem part_rafm : scan (.fork initial deck) 14 f_rafm 4 12517 17062 = true := by decide +kernel
theorem part_rafn : scan (.fork initial deck) 14 f_rafn 4 13517 17063 = true := by decide +kernel
theorem part_rafr : scan (.fork initial deck) 14 f_rafr 4 17517 17067 = true := by decide +kernel
theorem part_rafs : scan (.fork initial deck) 14 f_rafs 4 18517 17068 = true := by decide +kernel
theorem part_raf : scan (.fork initial deck) 15 f_raf 3 517 1705 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rafa
  · apply takeCell
    · decide +kernel
    · exact part_rafb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rafe
  · apply takeCell
    · decide +kernel
    · exact part_raff
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rafi
  · apply takeCell
    · decide +kernel
    · exact part_rafj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rafm
  · apply takeCell
    · decide +kernel
    · exact part_rafn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rafr
  · apply takeCell
    · decide +kernel
    · exact part_rafs

theorem part_raga : scan (.fork initial deck) 14 f_raga 4 617 17060 = true := by decide +kernel
theorem part_ragb : scan (.fork initial deck) 14 f_ragb 4 1617 17061 = true := by decide +kernel
theorem part_ragc : scan (.fork initial deck) 14 f_ragc 4 2617 17062 = true := by decide +kernel
theorem part_ragf : scan (.fork initial deck) 14 f_ragf 4 5617 17065 = true := by decide +kernel
theorem part_ragj : scan (.fork initial deck) 14 f_ragj 4 9617 17069 = true := by decide +kernel
theorem part_ragk : scan (.fork initial deck) 14 f_ragk 4 10617 17070 = true := by decide +kernel
theorem part_rag : scan (.fork initial deck) 15 f_rag 3 617 1706 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_raga
  · apply takeCell
    · decide +kernel
    · exact part_ragb
  · apply takeCell
    · decide +kernel
    · exact part_ragc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ragf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ragj
  · apply takeCell
    · decide +kernel
    · exact part_ragk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rah : scan (.fork initial deck) 15 f_rah 3 717 1707 = true := by decide +kernel
theorem part_rai : scan (.fork initial deck) 15 f_rai 3 817 1708 = true := by decide +kernel
theorem part_raje : scan (.fork initial deck) 14 f_raje 4 4917 17094 = true := by decide +kernel
theorem part_rajf : scan (.fork initial deck) 14 f_rajf 4 5917 17095 = true := by decide +kernel
theorem part_rajh : scan (.fork initial deck) 14 f_rajh 4 7917 17097 = true := by decide +kernel
theorem part_rajj : scan (.fork initial deck) 14 f_rajj 4 9917 17099 = true := by decide +kernel
theorem part_rajn : scan (.fork initial deck) 14 f_rajn 4 13917 17103 = true := by decide +kernel
theorem part_rajq : scan (.fork initial deck) 14 f_rajq 4 16917 17106 = true := by decide +kernel
theorem part_rajs : scan (.fork initial deck) 14 f_rajs 4 18917 17108 = true := by decide +kernel
theorem part_raj : scan (.fork initial deck) 15 f_raj 3 917 1709 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_raje
  · apply takeCell
    · decide +kernel
    · exact part_rajf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rajh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rajj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rajn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rajq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rajs

theorem part_raka : scan (.fork initial deck) 14 f_raka 4 1017 17100 = true := by decide +kernel
theorem part_rakb : scan (.fork initial deck) 14 f_rakb 4 2017 17101 = true := by decide +kernel
theorem part_rakc : scan (.fork initial deck) 14 f_rakc 4 3017 17102 = true := by decide +kernel
theorem part_rakd : scan (.fork initial deck) 14 f_rakd 4 4017 17103 = true := by decide +kernel
theorem part_rake : scan (.fork initial deck) 14 f_rake 4 5017 17104 = true := by decide +kernel
theorem part_rakf : scan (.fork initial deck) 14 f_rakf 4 6017 17105 = true := by decide +kernel
theorem part_rakj : scan (.fork initial deck) 14 f_rakj 4 10017 17109 = true := by decide +kernel
theorem part_rakm : scan (.fork initial deck) 14 f_rakm 4 13017 17112 = true := by decide +kernel
theorem part_rakr : scan (.fork initial deck) 14 f_rakr 4 18017 17117 = true := by decide +kernel
theorem part_rak : scan (.fork initial deck) 15 f_rak 3 1017 1710 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_raka
  · apply takeCell
    · decide +kernel
    · exact part_rakb
  · apply takeCell
    · decide +kernel
    · exact part_rakc
  · apply takeCell
    · decide +kernel
    · exact part_rakd
  · apply takeCell
    · decide +kernel
    · exact part_rake
  · apply takeCell
    · decide +kernel
    · exact part_rakf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rakj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rakm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rakr
  · decide +kernel

theorem part_ral : scan (.fork initial deck) 15 f_ral 3 1117 1711 = true := by decide +kernel
theorem part_ram : scan (.fork initial deck) 15 f_ram 3 1217 1712 = true := by decide +kernel
theorem part_rana : scan (.fork initial deck) 14 f_rana 4 1317 17130 = true := by decide +kernel
theorem part_ranb : scan (.fork initial deck) 14 f_ranb 4 2317 17131 = true := by decide +kernel
theorem part_rane : scan (.fork initial deck) 14 f_rane 4 5317 17134 = true := by decide +kernel
theorem part_ranj : scan (.fork initial deck) 14 f_ranj 4 10317 17139 = true := by decide +kernel
theorem part_rank : scan (.fork initial deck) 14 f_rank 4 11317 17140 = true := by decide +kernel
theorem part_ranl : scan (.fork initial deck) 14 f_ranl 4 12317 17141 = true := by decide +kernel
theorem part_ranm : scan (.fork initial deck) 14 f_ranm 4 13317 17142 = true := by decide +kernel
theorem part_rann : scan (.fork initial deck) 14 f_rann 4 14317 17143 = true := by decide +kernel
theorem part_ranq : scan (.fork initial deck) 14 f_ranq 4 17317 17146 = true := by decide +kernel
theorem part_ran : scan (.fork initial deck) 15 f_ran 3 1317 1713 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rana
  · apply takeCell
    · decide +kernel
    · exact part_ranb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rane
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ranj
  · apply takeCell
    · decide +kernel
    · exact part_rank
  · apply takeCell
    · decide +kernel
    · exact part_ranl
  · apply takeCell
    · decide +kernel
    · exact part_ranm
  · apply takeCell
    · decide +kernel
    · exact part_rann
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ranq
  · decide +kernel
  · decide +kernel

theorem part_raob : scan (.fork initial deck) 14 f_raob 4 2417 17141 = true := by decide +kernel
theorem part_raod : scan (.fork initial deck) 14 f_raod 4 4417 17143 = true := by decide +kernel
theorem part_raoj : scan (.fork initial deck) 14 f_raoj 4 10417 17149 = true := by decide +kernel
theorem part_raon : scan (.fork initial deck) 14 f_raon 4 14417 17153 = true := by decide +kernel
theorem part_rao : scan (.fork initial deck) 15 f_rao 3 1417 1714 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_raob
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_raod
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_raoj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_raon
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rap : scan (.fork initial deck) 15 f_rap 3 1517 1715 = true := by decide +kernel
theorem part_raq : scan (.fork initial deck) 15 f_raq 3 1617 1716 = true := by decide +kernel
theorem part_rarm : scan (.fork initial deck) 14 f_rarm 4 13717 17182 = true := by decide +kernel
theorem part_raro : scan (.fork initial deck) 14 f_raro 4 15717 17184 = true := by decide +kernel
theorem part_rarq : scan (.fork initial deck) 14 f_rarq 4 17717 17186 = true := by decide +kernel
theorem part_rarr : scan (.fork initial deck) 14 f_rarr 4 18717 17187 = true := by decide +kernel
theorem part_rar : scan (.fork initial deck) 15 f_rar 3 1717 1717 = true := by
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
    · exact part_rarm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_raro
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rarq
  · apply takeCell
    · decide +kernel
    · exact part_rarr
  · decide +kernel

theorem part_rasa : scan (.fork initial deck) 14 f_rasa 4 1817 17180 = true := by decide +kernel
theorem part_rasb : scan (.fork initial deck) 14 f_rasb 4 2817 17181 = true := by decide +kernel
theorem part_rasc : scan (.fork initial deck) 14 f_rasc 4 3817 17182 = true := by decide +kernel
theorem part_rase : scan (.fork initial deck) 14 f_rase 4 5817 17184 = true := by decide +kernel
theorem part_rasf : scan (.fork initial deck) 14 f_rasf 4 6817 17185 = true := by decide +kernel
theorem part_rash : scan (.fork initial deck) 14 f_rash 4 8817 17187 = true := by decide +kernel
theorem part_rasj : scan (.fork initial deck) 14 f_rasj 4 10817 17189 = true := by decide +kernel
theorem part_rasl : scan (.fork initial deck) 14 f_rasl 4 12817 17191 = true := by decide +kernel
theorem part_rasn : scan (.fork initial deck) 14 f_rasn 4 14817 17193 = true := by decide +kernel
theorem part_ras : scan (.fork initial deck) 15 f_ras 3 1817 1718 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rasa
  · apply takeCell
    · decide +kernel
    · exact part_rasb
  · apply takeCell
    · decide +kernel
    · exact part_rasc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rase
  · apply takeCell
    · decide +kernel
    · exact part_rasf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rash
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rasj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rasl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rasn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ra : scan (.fork initial deck) 16 f_ra 2 17 170 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rab
  · apply takeCell
    · decide +kernel
    · exact part_rac
  · apply takeCell
    · decide +kernel
    · exact part_rad
  · apply takeCell
    · decide +kernel
    · exact part_rae
  · apply takeCell
    · decide +kernel
    · exact part_raf
  · apply takeCell
    · decide +kernel
    · exact part_rag
  · apply takeCell
    · decide +kernel
    · exact part_rah
  · apply takeCell
    · decide +kernel
    · exact part_rai
  · apply takeCell
    · decide +kernel
    · exact part_raj
  · apply takeCell
    · decide +kernel
    · exact part_rak
  · apply takeCell
    · decide +kernel
    · exact part_ral
  · apply takeCell
    · decide +kernel
    · exact part_ram
  · apply takeCell
    · decide +kernel
    · exact part_ran
  · apply takeCell
    · decide +kernel
    · exact part_rao
  · apply takeCell
    · decide +kernel
    · exact part_rap
  · apply takeCell
    · decide +kernel
    · exact part_raq
  · apply takeCell
    · decide +kernel
    · exact part_rar
  · apply takeCell
    · decide +kernel
    · exact part_ras

theorem part_rbac : scan (.fork initial deck) 14 f_rbac 4 2027 17102 = true := by decide +kernel
theorem part_rbaf : scan (.fork initial deck) 14 f_rbaf 4 5027 17105 = true := by decide +kernel
theorem part_rbahm : scan (.fork initial deck) 13 f_rbahm 5 127027 171082 = true := by decide +kernel
theorem part_rbah : scan (.fork initial deck) 14 f_rbah 4 7027 17107 = true := by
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
    · exact part_rbahm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rbai : scan (.fork initial deck) 14 f_rbai 4 8027 17108 = true := by decide +kernel
theorem part_rbal : scan (.fork initial deck) 14 f_rbal 4 11027 17111 = true := by decide +kernel
theorem part_rbam : scan (.fork initial deck) 14 f_rbam 4 12027 17112 = true := by decide +kernel
theorem part_rbao : scan (.fork initial deck) 14 f_rbao 4 14027 17114 = true := by decide +kernel
theorem part_rba : scan (.fork initial deck) 15 f_rba 3 27 1710 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbac
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbaf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbah
  · apply takeCell
    · decide +kernel
    · exact part_rbai
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbal
  · apply takeCell
    · decide +kernel
    · exact part_rbam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rbb : scan (.fork initial deck) 15 f_rbb 3 127 1711 = true := by decide +kernel
theorem part_rbcb : scan (.fork initial deck) 14 f_rbcb 4 1227 17121 = true := by decide +kernel
theorem part_rbcc : scan (.fork initial deck) 14 f_rbcc 4 2227 17122 = true := by decide +kernel
theorem part_rbcd : scan (.fork initial deck) 14 f_rbcd 4 3227 17123 = true := by decide +kernel
theorem part_rbcf : scan (.fork initial deck) 14 f_rbcf 4 5227 17125 = true := by decide +kernel
theorem part_rbcj : scan (.fork initial deck) 14 f_rbcj 4 9227 17129 = true := by decide +kernel
theorem part_rbck : scan (.fork initial deck) 14 f_rbck 4 10227 17130 = true := by decide +kernel
theorem part_rbco : scan (.fork initial deck) 14 f_rbco 4 14227 17134 = true := by decide +kernel
theorem part_rbcp : scan (.fork initial deck) 14 f_rbcp 4 15227 17135 = true := by decide +kernel
theorem part_rbcs : scan (.fork initial deck) 14 f_rbcs 4 18227 17138 = true := by decide +kernel
theorem part_rbc : scan (.fork initial deck) 15 f_rbc 3 227 1712 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbcb
  · apply takeCell
    · decide +kernel
    · exact part_rbcc
  · apply takeCell
    · decide +kernel
    · exact part_rbcd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbcf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbcj
  · apply takeCell
    · decide +kernel
    · exact part_rbck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbco
  · apply takeCell
    · decide +kernel
    · exact part_rbcp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbcs

theorem part_rbd : scan (.fork initial deck) 15 f_rbd 3 327 1713 = true := by decide +kernel
theorem part_rbe : scan (.fork initial deck) 15 f_rbe 3 427 1714 = true := by decide +kernel
theorem part_rbf : scan (.fork initial deck) 15 f_rbf 3 527 1715 = true := by decide +kernel
theorem part_rbg : scan (.fork initial deck) 15 f_rbg 3 627 1716 = true := by decide +kernel
theorem part_rbh : scan (.fork initial deck) 15 f_rbh 3 727 1717 = true := by decide +kernel
theorem part_rbi : scan (.fork initial deck) 15 f_rbi 3 827 1718 = true := by decide +kernel
theorem part_rbj : scan (.fork initial deck) 15 f_rbj 3 927 1719 = true := by decide +kernel
theorem part_rbkj : scan (.fork initial deck) 14 f_rbkj 4 10027 17209 = true := by decide +kernel
theorem part_rbkk : scan (.fork initial deck) 14 f_rbkk 4 11027 17210 = true := by decide +kernel
theorem part_rbkn : scan (.fork initial deck) 14 f_rbkn 4 14027 17213 = true := by decide +kernel
theorem part_rbko : scan (.fork initial deck) 14 f_rbko 4 15027 17214 = true := by decide +kernel
theorem part_rbkr : scan (.fork initial deck) 14 f_rbkr 4 18027 17217 = true := by decide +kernel
theorem part_rbks : scan (.fork initial deck) 14 f_rbks 4 19027 17218 = true := by decide +kernel
theorem part_rbk : scan (.fork initial deck) 15 f_rbk 3 1027 1720 = true := by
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
    · exact part_rbkj
  · apply takeCell
    · decide +kernel
    · exact part_rbkk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbkn
  · apply takeCell
    · decide +kernel
    · exact part_rbko
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbkr
  · apply takeCell
    · decide +kernel
    · exact part_rbks

theorem part_rbl : scan (.fork initial deck) 15 f_rbl 3 1127 1721 = true := by decide +kernel
theorem part_rbm : scan (.fork initial deck) 15 f_rbm 3 1227 1722 = true := by decide +kernel
theorem part_rbo : scan (.fork initial deck) 15 f_rbo 3 1427 1724 = true := by decide +kernel
theorem part_rbp : scan (.fork initial deck) 15 f_rbp 3 1527 1725 = true := by decide +kernel
theorem part_rbq : scan (.fork initial deck) 15 f_rbq 3 1627 1726 = true := by decide +kernel
theorem part_rbr : scan (.fork initial deck) 15 f_rbr 3 1727 1727 = true := by decide +kernel
theorem part_rbs : scan (.fork initial deck) 15 f_rbs 3 1827 1728 = true := by decide +kernel
theorem part_rb : scan (.fork initial deck) 16 f_rb 2 27 171 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rba
  · apply takeCell
    · decide +kernel
    · exact part_rbb
  · apply takeCell
    · decide +kernel
    · exact part_rbc
  · apply takeCell
    · decide +kernel
    · exact part_rbd
  · apply takeCell
    · decide +kernel
    · exact part_rbe
  · apply takeCell
    · decide +kernel
    · exact part_rbf
  · apply takeCell
    · decide +kernel
    · exact part_rbg
  · apply takeCell
    · decide +kernel
    · exact part_rbh
  · apply takeCell
    · decide +kernel
    · exact part_rbi
  · apply takeCell
    · decide +kernel
    · exact part_rbj
  · apply takeCell
    · decide +kernel
    · exact part_rbk
  · apply takeCell
    · decide +kernel
    · exact part_rbl
  · apply takeCell
    · decide +kernel
    · exact part_rbm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rbo
  · apply takeCell
    · decide +kernel
    · exact part_rbp
  · apply takeCell
    · decide +kernel
    · exact part_rbq
  · apply takeCell
    · decide +kernel
    · exact part_rbr
  · apply takeCell
    · decide +kernel
    · exact part_rbs

theorem part_rcb : scan (.fork initial deck) 15 f_rcb 3 137 1721 = true := by decide +kernel
theorem part_rcc : scan (.fork initial deck) 15 f_rcc 3 237 1722 = true := by decide +kernel
theorem part_rcd : scan (.fork initial deck) 15 f_rcd 3 337 1723 = true := by decide +kernel
theorem part_rce : scan (.fork initial deck) 15 f_rce 3 437 1724 = true := by decide +kernel
theorem part_rcg : scan (.fork initial deck) 15 f_rcg 3 637 1726 = true := by decide +kernel
theorem part_rchi : scan (.fork initial deck) 14 f_rchi 4 8737 17278 = true := by decide +kernel
theorem part_rchj : scan (.fork initial deck) 14 f_rchj 4 9737 17279 = true := by decide +kernel
theorem part_rchk : scan (.fork initial deck) 14 f_rchk 4 10737 17280 = true := by decide +kernel
theorem part_rchn : scan (.fork initial deck) 14 f_rchn 4 13737 17283 = true := by decide +kernel
theorem part_rchpi : scan (.fork initial deck) 13 f_rchpi 5 95737 172858 = true := by decide +kernel
theorem part_rchpj : scan (.fork initial deck) 13 f_rchpj 5 105737 172859 = true := by decide +kernel
theorem part_rchp : scan (.fork initial deck) 14 f_rchp 4 15737 17285 = true := by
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
    · exact part_rchpi
  · apply takeCell
    · decide +kernel
    · exact part_rchpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rch : scan (.fork initial deck) 15 f_rch 3 737 1727 = true := by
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
    · exact part_rchi
  · apply takeCell
    · decide +kernel
    · exact part_rchj
  · apply takeCell
    · decide +kernel
    · exact part_rchk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rchn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rchp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rci : scan (.fork initial deck) 15 f_rci 3 837 1728 = true := by decide +kernel
theorem part_rcj : scan (.fork initial deck) 15 f_rcj 3 937 1729 = true := by decide +kernel
theorem part_rcl : scan (.fork initial deck) 15 f_rcl 3 1137 1731 = true := by decide +kernel
theorem part_rco : scan (.fork initial deck) 15 f_rco 3 1437 1734 = true := by decide +kernel
theorem part_rcp : scan (.fork initial deck) 15 f_rcp 3 1537 1735 = true := by decide +kernel
theorem part_rcq : scan (.fork initial deck) 15 f_rcq 3 1637 1736 = true := by decide +kernel
theorem part_rcs : scan (.fork initial deck) 15 f_rcs 3 1837 1738 = true := by decide +kernel
theorem part_rc : scan (.fork initial deck) 16 f_rc 2 37 172 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rcb
  · apply takeCell
    · decide +kernel
    · exact part_rcc
  · apply takeCell
    · decide +kernel
    · exact part_rcd
  · apply takeCell
    · decide +kernel
    · exact part_rce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rcg
  · apply takeCell
    · decide +kernel
    · exact part_rch
  · apply takeCell
    · decide +kernel
    · exact part_rci
  · apply takeCell
    · decide +kernel
    · exact part_rcj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rcl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rco
  · apply takeCell
    · decide +kernel
    · exact part_rcp
  · apply takeCell
    · decide +kernel
    · exact part_rcq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rcs

theorem part_rda : scan (.fork initial deck) 15 f_rda 3 47 1730 = true := by decide +kernel
theorem part_rdc : scan (.fork initial deck) 15 f_rdc 3 247 1732 = true := by decide +kernel
theorem part_rdd : scan (.fork initial deck) 15 f_rdd 3 347 1733 = true := by decide +kernel
theorem part_rdeb : scan (.fork initial deck) 14 f_rdeb 4 1447 17341 = true := by decide +kernel
theorem part_rdee : scan (.fork initial deck) 14 f_rdee 4 4447 17344 = true := by decide +kernel
theorem part_rdem : scan (.fork initial deck) 14 f_rdem 4 12447 17352 = true := by decide +kernel
theorem part_rdeo : scan (.fork initial deck) 14 f_rdeo 4 14447 17354 = true := by decide +kernel
theorem part_rdeq : scan (.fork initial deck) 14 f_rdeq 4 16447 17356 = true := by decide +kernel
theorem part_rde : scan (.fork initial deck) 15 f_rde 3 447 1734 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rdeb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rdee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rdem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rdeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rdeq
  · decide +kernel
  · decide +kernel

theorem part_rdf : scan (.fork initial deck) 15 f_rdf 3 547 1735 = true := by decide +kernel
theorem part_rdg : scan (.fork initial deck) 15 f_rdg 3 647 1736 = true := by decide +kernel
theorem part_rd : scan (.fork initial deck) 16 f_rd 2 47 173 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rda
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rdc
  · apply takeCell
    · decide +kernel
    · exact part_rdd
  · apply takeCell
    · decide +kernel
    · exact part_rde
  · apply takeCell
    · decide +kernel
    · exact part_rdf
  · apply takeCell
    · decide +kernel
    · exact part_rdg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_reb : scan (.fork initial deck) 15 f_reb 3 157 1741 = true := by decide +kernel
theorem part_rec : scan (.fork initial deck) 15 f_rec 3 257 1742 = true := by decide +kernel
theorem part_reg : scan (.fork initial deck) 15 f_reg 3 657 1746 = true := by decide +kernel
theorem part_rej : scan (.fork initial deck) 15 f_rej 3 957 1749 = true := by decide +kernel
theorem part_rel : scan (.fork initial deck) 15 f_rel 3 1157 1751 = true := by decide +kernel
theorem part_rem : scan (.fork initial deck) 15 f_rem 3 1257 1752 = true := by decide +kernel
theorem part_ren : scan (.fork initial deck) 15 f_ren 3 1357 1753 = true := by decide +kernel
theorem part_repik : scan (.fork initial deck) 13 f_repik 5 109557 175590 = true := by decide +kernel
theorem part_repim : scan (.fork initial deck) 13 f_repim 5 129557 175592 = true := by decide +kernel
theorem part_repi : scan (.fork initial deck) 14 f_repi 4 9557 17558 = true := by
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
    · exact part_repik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_repim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_repk : scan (.fork initial deck) 14 f_repk 4 11557 17560 = true := by decide +kernel
theorem part_repm : scan (.fork initial deck) 14 f_repm 4 13557 17562 = true := by decide +kernel
theorem part_repn : scan (.fork initial deck) 14 f_repn 4 14557 17563 = true := by decide +kernel
theorem part_repp : scan (.fork initial deck) 14 f_repp 4 16557 17565 = true := by decide +kernel
theorem part_rep : scan (.fork initial deck) 15 f_rep 3 1557 1755 = true := by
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
    · exact part_repi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_repk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_repm
  · apply takeCell
    · decide +kernel
    · exact part_repn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_repp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_req : scan (.fork initial deck) 15 f_req 3 1657 1756 = true := by decide +kernel
theorem part_rer : scan (.fork initial deck) 15 f_rer 3 1757 1757 = true := by decide +kernel
theorem part_res : scan (.fork initial deck) 15 f_res 3 1857 1758 = true := by decide +kernel
theorem part_re : scan (.fork initial deck) 16 f_re 2 57 174 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_reb
  · apply takeCell
    · decide +kernel
    · exact part_rec
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_reg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rel
  · apply takeCell
    · decide +kernel
    · exact part_rem
  · apply takeCell
    · decide +kernel
    · exact part_ren
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rep
  · apply takeCell
    · decide +kernel
    · exact part_req
  · apply takeCell
    · decide +kernel
    · exact part_rer
  · apply takeCell
    · decide +kernel
    · exact part_res

theorem part_rfa : scan (.fork initial deck) 15 f_rfa 3 67 1750 = true := by decide +kernel
theorem part_rfb : scan (.fork initial deck) 15 f_rfb 3 167 1751 = true := by decide +kernel
theorem part_rfca : scan (.fork initial deck) 14 f_rfca 4 267 17520 = true := by decide +kernel
theorem part_rfcc : scan (.fork initial deck) 14 f_rfcc 4 2267 17522 = true := by decide +kernel
theorem part_rfcj : scan (.fork initial deck) 14 f_rfcj 4 9267 17529 = true := by decide +kernel
theorem part_rfckd : scan (.fork initial deck) 13 f_rfckd 5 40267 175303 = true := by decide +kernel
theorem part_rfcke : scan (.fork initial deck) 13 f_rfcke 5 50267 175304 = true := by decide +kernel
theorem part_rfck : scan (.fork initial deck) 14 f_rfck 4 10267 17530 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rfckd
  · apply takeCell
    · decide +kernel
    · exact part_rfcke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rfc : scan (.fork initial deck) 15 f_rfc 3 267 1752 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rfca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rfcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rfcj
  · apply takeCell
    · decide +kernel
    · exact part_rfck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rfd : scan (.fork initial deck) 15 f_rfd 3 367 1753 = true := by decide +kernel
theorem part_rfe : scan (.fork initial deck) 15 f_rfe 3 467 1754 = true := by decide +kernel
theorem part_rff : scan (.fork initial deck) 15 f_rff 3 567 1755 = true := by decide +kernel
theorem part_rfgg : scan (.fork initial deck) 14 f_rfgg 4 6667 17566 = true := by decide +kernel
theorem part_rfgn : scan (.fork initial deck) 14 f_rfgn 4 13667 17573 = true := by decide +kernel
theorem part_rfgo : scan (.fork initial deck) 14 f_rfgo 4 14667 17574 = true := by decide +kernel
theorem part_rfgp : scan (.fork initial deck) 14 f_rfgp 4 15667 17575 = true := by decide +kernel
theorem part_rfgq : scan (.fork initial deck) 14 f_rfgq 4 16667 17576 = true := by decide +kernel
theorem part_rfg : scan (.fork initial deck) 15 f_rfg 3 667 1756 = true := by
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
    · exact part_rfgg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rfgn
  · apply takeCell
    · decide +kernel
    · exact part_rfgo
  · apply takeCell
    · decide +kernel
    · exact part_rfgp
  · apply takeCell
    · decide +kernel
    · exact part_rfgq
  · decide +kernel
  · decide +kernel

theorem part_rfh : scan (.fork initial deck) 15 f_rfh 3 767 1757 = true := by decide +kernel
theorem part_rfi : scan (.fork initial deck) 15 f_rfi 3 867 1758 = true := by decide +kernel
theorem part_rfj : scan (.fork initial deck) 15 f_rfj 3 967 1759 = true := by decide +kernel
theorem part_rfk : scan (.fork initial deck) 15 f_rfk 3 1067 1760 = true := by decide +kernel
theorem part_rfn : scan (.fork initial deck) 15 f_rfn 3 1367 1763 = true := by decide +kernel
theorem part_rfp : scan (.fork initial deck) 15 f_rfp 3 1567 1765 = true := by decide +kernel
theorem part_rf : scan (.fork initial deck) 16 f_rf 2 67 175 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rfa
  · apply takeCell
    · decide +kernel
    · exact part_rfb
  · apply takeCell
    · decide +kernel
    · exact part_rfc
  · apply takeCell
    · decide +kernel
    · exact part_rfd
  · apply takeCell
    · decide +kernel
    · exact part_rfe
  · apply takeCell
    · decide +kernel
    · exact part_rff
  · apply takeCell
    · decide +kernel
    · exact part_rfg
  · apply takeCell
    · decide +kernel
    · exact part_rfh
  · apply takeCell
    · decide +kernel
    · exact part_rfi
  · apply takeCell
    · decide +kernel
    · exact part_rfj
  · apply takeCell
    · decide +kernel
    · exact part_rfk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rfn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rfp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rgd : scan (.fork initial deck) 15 f_rgd 3 377 1763 = true := by decide +kernel
theorem part_rge : scan (.fork initial deck) 15 f_rge 3 477 1764 = true := by decide +kernel
theorem part_rgh : scan (.fork initial deck) 15 f_rgh 3 777 1767 = true := by decide +kernel
theorem part_rgi : scan (.fork initial deck) 15 f_rgi 3 877 1768 = true := by decide +kernel
theorem part_rgj : scan (.fork initial deck) 15 f_rgj 3 977 1769 = true := by decide +kernel
theorem part_rgn : scan (.fork initial deck) 15 f_rgn 3 1377 1773 = true := by decide +kernel
theorem part_rgo : scan (.fork initial deck) 15 f_rgo 3 1477 1774 = true := by decide +kernel
theorem part_rgpe : scan (.fork initial deck) 14 f_rgpe 4 5577 17754 = true := by decide +kernel
theorem part_rgpgi : scan (.fork initial deck) 13 f_rgpgi 5 87577 177568 = true := by decide +kernel
theorem part_rgpgk : scan (.fork initial deck) 13 f_rgpgk 5 107577 177570 = true := by decide +kernel
theorem part_rgpg : scan (.fork initial deck) 14 f_rgpg 4 7577 17756 = true := by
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
    · exact part_rgpgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgpgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rgpi : scan (.fork initial deck) 14 f_rgpi 4 9577 17758 = true := by decide +kernel
theorem part_rgpj : scan (.fork initial deck) 14 f_rgpj 4 10577 17759 = true := by decide +kernel
theorem part_rgpq : scan (.fork initial deck) 14 f_rgpq 4 17577 17766 = true := by decide +kernel
theorem part_rgp : scan (.fork initial deck) 15 f_rgp 3 1577 1775 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgpe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgpg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgpi
  · apply takeCell
    · decide +kernel
    · exact part_rgpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgpq
  · decide +kernel
  · decide +kernel

theorem part_rgq : scan (.fork initial deck) 15 f_rgq 3 1677 1776 = true := by decide +kernel
theorem part_rgrf : scan (.fork initial deck) 14 f_rgrf 4 6777 17775 = true := by decide +kernel
theorem part_rgrg : scan (.fork initial deck) 14 f_rgrg 4 7777 17776 = true := by decide +kernel
theorem part_rgri : scan (.fork initial deck) 14 f_rgri 4 9777 17778 = true := by decide +kernel
theorem part_rgrm : scan (.fork initial deck) 14 f_rgrm 4 13777 17782 = true := by decide +kernel
theorem part_rgrq : scan (.fork initial deck) 14 f_rgrq 4 17777 17786 = true := by decide +kernel
theorem part_rgr : scan (.fork initial deck) 15 f_rgr 3 1777 1777 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgrf
  · apply takeCell
    · decide +kernel
    · exact part_rgrg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgri
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgrm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgrq
  · decide +kernel
  · decide +kernel

theorem part_rgsa : scan (.fork initial deck) 14 f_rgsa 4 1877 17780 = true := by decide +kernel
theorem part_rgsb : scan (.fork initial deck) 14 f_rgsb 4 2877 17781 = true := by decide +kernel
theorem part_rgsd : scan (.fork initial deck) 14 f_rgsd 4 4877 17783 = true := by decide +kernel
theorem part_rgs : scan (.fork initial deck) 15 f_rgs 3 1877 1778 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rgsa
  · apply takeCell
    · decide +kernel
    · exact part_rgsb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgsd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rg : scan (.fork initial deck) 16 f_rg 2 77 176 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgd
  · apply takeCell
    · decide +kernel
    · exact part_rge
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgh
  · apply takeCell
    · decide +kernel
    · exact part_rgi
  · apply takeCell
    · decide +kernel
    · exact part_rgj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rgn
  · apply takeCell
    · decide +kernel
    · exact part_rgo
  · apply takeCell
    · decide +kernel
    · exact part_rgp
  · apply takeCell
    · decide +kernel
    · exact part_rgq
  · apply takeCell
    · decide +kernel
    · exact part_rgr
  · apply takeCell
    · decide +kernel
    · exact part_rgs

theorem part_rha : scan (.fork initial deck) 15 f_rha 3 87 1770 = true := by decide +kernel
theorem part_rhb : scan (.fork initial deck) 15 f_rhb 3 187 1771 = true := by decide +kernel
theorem part_rhc : scan (.fork initial deck) 15 f_rhc 3 287 1772 = true := by decide +kernel
theorem part_rhd : scan (.fork initial deck) 15 f_rhd 3 387 1773 = true := by decide +kernel
theorem part_rhee : scan (.fork initial deck) 14 f_rhee 4 4487 17744 = true := by decide +kernel
theorem part_rheg : scan (.fork initial deck) 14 f_rheg 4 6487 17746 = true := by decide +kernel
theorem part_rhei : scan (.fork initial deck) 14 f_rhei 4 8487 17748 = true := by decide +kernel
theorem part_rhek : scan (.fork initial deck) 14 f_rhek 4 10487 17750 = true := by decide +kernel
theorem part_rhe : scan (.fork initial deck) 15 f_rhe 3 487 1774 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rhee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rheg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rhei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rhek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rhf : scan (.fork initial deck) 15 f_rhf 3 587 1775 = true := by decide +kernel
theorem part_rhg : scan (.fork initial deck) 15 f_rhg 3 687 1776 = true := by decide +kernel
theorem part_rhi : scan (.fork initial deck) 15 f_rhi 3 887 1778 = true := by decide +kernel
theorem part_rhj : scan (.fork initial deck) 15 f_rhj 3 987 1779 = true := by decide +kernel
theorem part_rhk : scan (.fork initial deck) 15 f_rhk 3 1087 1780 = true := by decide +kernel
theorem part_rhl : scan (.fork initial deck) 15 f_rhl 3 1187 1781 = true := by decide +kernel
theorem part_rh : scan (.fork initial deck) 16 f_rh 2 87 177 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rha
  · apply takeCell
    · decide +kernel
    · exact part_rhb
  · apply takeCell
    · decide +kernel
    · exact part_rhc
  · apply takeCell
    · decide +kernel
    · exact part_rhd
  · apply takeCell
    · decide +kernel
    · exact part_rhe
  · apply takeCell
    · decide +kernel
    · exact part_rhf
  · apply takeCell
    · decide +kernel
    · exact part_rhg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rhi
  · apply takeCell
    · decide +kernel
    · exact part_rhj
  · apply takeCell
    · decide +kernel
    · exact part_rhk
  · apply takeCell
    · decide +kernel
    · exact part_rhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ri : scan (.fork initial deck) 16 f_ri 2 97 178 = true := by decide +kernel
theorem part_rjb : scan (.fork initial deck) 15 f_rjb 3 207 1791 = true := by decide +kernel
theorem part_rjc : scan (.fork initial deck) 15 f_rjc 3 307 1792 = true := by decide +kernel
theorem part_rjd : scan (.fork initial deck) 15 f_rjd 3 407 1793 = true := by decide +kernel
theorem part_rjf : scan (.fork initial deck) 15 f_rjf 3 607 1795 = true := by decide +kernel
theorem part_rjgc : scan (.fork initial deck) 14 f_rjgc 4 2707 17962 = true := by decide +kernel
theorem part_rjgf : scan (.fork initial deck) 14 f_rjgf 4 5707 17965 = true := by decide +kernel
theorem part_rjggk : scan (.fork initial deck) 13 f_rjggk 5 106707 179670 = true := by decide +kernel
theorem part_rjgg : scan (.fork initial deck) 14 f_rjgg 4 6707 17966 = true := by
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
    · exact part_rjggk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rjgi : scan (.fork initial deck) 14 f_rjgi 4 8707 17968 = true := by decide +kernel
theorem part_rjgk : scan (.fork initial deck) 14 f_rjgk 4 10707 17970 = true := by decide +kernel
theorem part_rjg : scan (.fork initial deck) 15 f_rjg 3 707 1796 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjgc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjgf
  · apply takeCell
    · decide +kernel
    · exact part_rjgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjgk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rjh : scan (.fork initial deck) 15 f_rjh 3 807 1797 = true := by decide +kernel
theorem part_rjic : scan (.fork initial deck) 14 f_rjic 4 2907 17982 = true := by decide +kernel
theorem part_rjie : scan (.fork initial deck) 14 f_rjie 4 4907 17984 = true := by decide +kernel
theorem part_rjig : scan (.fork initial deck) 14 f_rjig 4 6907 17986 = true := by decide +kernel
theorem part_rjio : scan (.fork initial deck) 14 f_rjio 4 14907 17994 = true := by decide +kernel
theorem part_rjip : scan (.fork initial deck) 14 f_rjip 4 15907 17995 = true := by decide +kernel
theorem part_rji : scan (.fork initial deck) 15 f_rji 3 907 1798 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjig
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjio
  · apply takeCell
    · decide +kernel
    · exact part_rjip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rjjj : scan (.fork initial deck) 14 f_rjjj 4 10007 17999 = true := by decide +kernel
theorem part_rjjk : scan (.fork initial deck) 14 f_rjjk 4 11007 18000 = true := by decide +kernel
theorem part_rjjl : scan (.fork initial deck) 14 f_rjjl 4 12007 18001 = true := by decide +kernel
theorem part_rjjo : scan (.fork initial deck) 14 f_rjjo 4 15007 18004 = true := by decide +kernel
theorem part_rjjq : scan (.fork initial deck) 14 f_rjjq 4 17007 18006 = true := by decide +kernel
theorem part_rjjr : scan (.fork initial deck) 14 f_rjjr 4 18007 18007 = true := by decide +kernel
theorem part_rjj : scan (.fork initial deck) 15 f_rjj 3 1007 1799 = true := by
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
    · exact part_rjjj
  · apply takeCell
    · decide +kernel
    · exact part_rjjk
  · apply takeCell
    · decide +kernel
    · exact part_rjjl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjjo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjjq
  · apply takeCell
    · decide +kernel
    · exact part_rjjr
  · decide +kernel

theorem part_rjkb : scan (.fork initial deck) 14 f_rjkb 4 2107 18001 = true := by decide +kernel
theorem part_rjkc : scan (.fork initial deck) 14 f_rjkc 4 3107 18002 = true := by decide +kernel
theorem part_rjkd : scan (.fork initial deck) 14 f_rjkd 4 4107 18003 = true := by decide +kernel
theorem part_rjke : scan (.fork initial deck) 14 f_rjke 4 5107 18004 = true := by decide +kernel
theorem part_rjki : scan (.fork initial deck) 14 f_rjki 4 9107 18008 = true := by decide +kernel
theorem part_rjkj : scan (.fork initial deck) 14 f_rjkj 4 10107 18009 = true := by decide +kernel
theorem part_rjkk : scan (.fork initial deck) 14 f_rjkk 4 11107 18010 = true := by decide +kernel
theorem part_rjkm : scan (.fork initial deck) 14 f_rjkm 4 13107 18012 = true := by decide +kernel
theorem part_rjko : scan (.fork initial deck) 14 f_rjko 4 15107 18014 = true := by decide +kernel
theorem part_rjkq : scan (.fork initial deck) 14 f_rjkq 4 17107 18016 = true := by decide +kernel
theorem part_rjkr : scan (.fork initial deck) 14 f_rjkr 4 18107 18017 = true := by decide +kernel
theorem part_rjks : scan (.fork initial deck) 14 f_rjks 4 19107 18018 = true := by decide +kernel
theorem part_rjk : scan (.fork initial deck) 15 f_rjk 3 1107 1800 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjkb
  · apply takeCell
    · decide +kernel
    · exact part_rjkc
  · apply takeCell
    · decide +kernel
    · exact part_rjkd
  · apply takeCell
    · decide +kernel
    · exact part_rjke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjki
  · apply takeCell
    · decide +kernel
    · exact part_rjkj
  · apply takeCell
    · decide +kernel
    · exact part_rjkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjkq
  · apply takeCell
    · decide +kernel
    · exact part_rjkr
  · apply takeCell
    · decide +kernel
    · exact part_rjks

theorem part_rjl : scan (.fork initial deck) 15 f_rjl 3 1207 1801 = true := by decide +kernel
theorem part_rjmb : scan (.fork initial deck) 14 f_rjmb 4 2307 18021 = true := by decide +kernel
theorem part_rjmc : scan (.fork initial deck) 14 f_rjmc 4 3307 18022 = true := by decide +kernel
theorem part_rjmf : scan (.fork initial deck) 14 f_rjmf 4 6307 18025 = true := by decide +kernel
theorem part_rjmg : scan (.fork initial deck) 14 f_rjmg 4 7307 18026 = true := by decide +kernel
theorem part_rjm : scan (.fork initial deck) 15 f_rjm 3 1307 1802 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjmb
  · apply takeCell
    · decide +kernel
    · exact part_rjmc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjmf
  · apply takeCell
    · decide +kernel
    · exact part_rjmg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rjn : scan (.fork initial deck) 15 f_rjn 3 1407 1803 = true := by decide +kernel
theorem part_rjo : scan (.fork initial deck) 15 f_rjo 3 1507 1804 = true := by decide +kernel
theorem part_rjp : scan (.fork initial deck) 15 f_rjp 3 1607 1805 = true := by decide +kernel
theorem part_rjr : scan (.fork initial deck) 15 f_rjr 3 1807 1807 = true := by decide +kernel
theorem part_rjs : scan (.fork initial deck) 15 f_rjs 3 1907 1808 = true := by decide +kernel
theorem part_rj : scan (.fork initial deck) 16 f_rj 2 107 179 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjb
  · apply takeCell
    · decide +kernel
    · exact part_rjc
  · apply takeCell
    · decide +kernel
    · exact part_rjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjf
  · apply takeCell
    · decide +kernel
    · exact part_rjg
  · apply takeCell
    · decide +kernel
    · exact part_rjh
  · apply takeCell
    · decide +kernel
    · exact part_rji
  · apply takeCell
    · decide +kernel
    · exact part_rjj
  · apply takeCell
    · decide +kernel
    · exact part_rjk
  · apply takeCell
    · decide +kernel
    · exact part_rjl
  · apply takeCell
    · decide +kernel
    · exact part_rjm
  · apply takeCell
    · decide +kernel
    · exact part_rjn
  · apply takeCell
    · decide +kernel
    · exact part_rjo
  · apply takeCell
    · decide +kernel
    · exact part_rjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rjr
  · apply takeCell
    · decide +kernel
    · exact part_rjs

theorem part_rkj : scan (.fork initial deck) 15 f_rkj 3 1017 1809 = true := by decide +kernel
theorem part_rko : scan (.fork initial deck) 15 f_rko 3 1517 1814 = true := by decide +kernel
theorem part_rkp : scan (.fork initial deck) 15 f_rkp 3 1617 1815 = true := by decide +kernel
theorem part_rkq : scan (.fork initial deck) 15 f_rkq 3 1717 1816 = true := by decide +kernel
theorem part_rkr : scan (.fork initial deck) 15 f_rkr 3 1817 1817 = true := by decide +kernel
theorem part_rks : scan (.fork initial deck) 15 f_rks 3 1917 1818 = true := by decide +kernel
theorem part_rk : scan (.fork initial deck) 16 f_rk 2 117 180 = true := by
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
    · exact part_rkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rko
  · apply takeCell
    · decide +kernel
    · exact part_rkp
  · apply takeCell
    · decide +kernel
    · exact part_rkq
  · apply takeCell
    · decide +kernel
    · exact part_rkr
  · apply takeCell
    · decide +kernel
    · exact part_rks

theorem part_rla : scan (.fork initial deck) 15 f_rla 3 127 1810 = true := by decide +kernel
theorem part_rlb : scan (.fork initial deck) 15 f_rlb 3 227 1811 = true := by decide +kernel
theorem part_rlc : scan (.fork initial deck) 15 f_rlc 3 327 1812 = true := by decide +kernel
theorem part_rld : scan (.fork initial deck) 15 f_rld 3 427 1813 = true := by decide +kernel
theorem part_rleb : scan (.fork initial deck) 14 f_rleb 4 1527 18141 = true := by decide +kernel
theorem part_rlec : scan (.fork initial deck) 14 f_rlec 4 2527 18142 = true := by decide +kernel
theorem part_rleg : scan (.fork initial deck) 14 f_rleg 4 6527 18146 = true := by decide +kernel
theorem part_rleh : scan (.fork initial deck) 14 f_rleh 4 7527 18147 = true := by decide +kernel
theorem part_rle : scan (.fork initial deck) 15 f_rle 3 527 1814 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rleb
  · apply takeCell
    · decide +kernel
    · exact part_rlec
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rleg
  · apply takeCell
    · decide +kernel
    · exact part_rleh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rlf : scan (.fork initial deck) 15 f_rlf 3 627 1815 = true := by decide +kernel
theorem part_rlg : scan (.fork initial deck) 15 f_rlg 3 727 1816 = true := by decide +kernel
theorem part_rlh : scan (.fork initial deck) 15 f_rlh 3 827 1817 = true := by decide +kernel
theorem part_rli : scan (.fork initial deck) 15 f_rli 3 927 1818 = true := by decide +kernel
theorem part_rlj : scan (.fork initial deck) 15 f_rlj 3 1027 1819 = true := by decide +kernel
theorem part_rll : scan (.fork initial deck) 15 f_rll 3 1227 1821 = true := by decide +kernel
theorem part_rlm : scan (.fork initial deck) 15 f_rlm 3 1327 1822 = true := by decide +kernel
theorem part_rln : scan (.fork initial deck) 15 f_rln 3 1427 1823 = true := by decide +kernel
theorem part_rlp : scan (.fork initial deck) 15 f_rlp 3 1627 1825 = true := by decide +kernel
theorem part_rl : scan (.fork initial deck) 16 f_rl 2 127 181 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rla
  · apply takeCell
    · decide +kernel
    · exact part_rlb
  · apply takeCell
    · decide +kernel
    · exact part_rlc
  · apply takeCell
    · decide +kernel
    · exact part_rld
  · apply takeCell
    · decide +kernel
    · exact part_rle
  · apply takeCell
    · decide +kernel
    · exact part_rlf
  · apply takeCell
    · decide +kernel
    · exact part_rlg
  · apply takeCell
    · decide +kernel
    · exact part_rlh
  · apply takeCell
    · decide +kernel
    · exact part_rli
  · apply takeCell
    · decide +kernel
    · exact part_rlj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rll
  · apply takeCell
    · decide +kernel
    · exact part_rlm
  · apply takeCell
    · decide +kernel
    · exact part_rln
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rlp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rmb : scan (.fork initial deck) 15 f_rmb 3 237 1821 = true := by decide +kernel
theorem part_rmjf : scan (.fork initial deck) 14 f_rmjf 4 6037 18295 = true := by decide +kernel
theorem part_rmjh : scan (.fork initial deck) 14 f_rmjh 4 8037 18297 = true := by decide +kernel
theorem part_rmjn : scan (.fork initial deck) 14 f_rmjn 4 14037 18303 = true := by decide +kernel
theorem part_rmjo : scan (.fork initial deck) 14 f_rmjo 4 15037 18304 = true := by decide +kernel
theorem part_rmjp : scan (.fork initial deck) 14 f_rmjp 4 16037 18305 = true := by decide +kernel
theorem part_rmjqhd : scan (.fork initial deck) 12 f_rmjqhd 6 387037 1830673 = true := by decide +kernel
theorem part_rmjqhe : scan (.fork initial deck) 12 f_rmjqhe 6 487037 1830674 = true := by decide +kernel
theorem part_rmjqhk : scan (.fork initial deck) 12 f_rmjqhk 6 1087037 1830680 = true := by decide +kernel
theorem part_rmjqh : scan (.fork initial deck) 13 f_rmjqh 5 87037 183067 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmjqhd
  · apply takeCell
    · decide +kernel
    · exact part_rmjqhe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmjqhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rmjq : scan (.fork initial deck) 14 f_rmjq 4 17037 18306 = true := by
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
    · exact part_rmjqh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rmj : scan (.fork initial deck) 15 f_rmj 3 1037 1829 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmjh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmjn
  · apply takeCell
    · decide +kernel
    · exact part_rmjo
  · apply takeCell
    · decide +kernel
    · exact part_rmjp
  · apply takeCell
    · decide +kernel
    · exact part_rmjq
  · decide +kernel
  · decide +kernel

theorem part_rmk : scan (.fork initial deck) 15 f_rmk 3 1137 1830 = true := by decide +kernel
theorem part_rmrl : scan (.fork initial deck) 14 f_rmrl 4 12837 18381 = true := by decide +kernel
theorem part_rmrm : scan (.fork initial deck) 14 f_rmrm 4 13837 18382 = true := by decide +kernel
theorem part_rmrq : scan (.fork initial deck) 14 f_rmrq 4 17837 18386 = true := by decide +kernel
theorem part_rmrr : scan (.fork initial deck) 14 f_rmrr 4 18837 18387 = true := by decide +kernel
theorem part_rmrs : scan (.fork initial deck) 14 f_rmrs 4 19837 18388 = true := by decide +kernel
theorem part_rmr : scan (.fork initial deck) 15 f_rmr 3 1837 1837 = true := by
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
    · exact part_rmrl
  · apply takeCell
    · decide +kernel
    · exact part_rmrm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmrq
  · apply takeCell
    · decide +kernel
    · exact part_rmrr
  · apply takeCell
    · decide +kernel
    · exact part_rmrs

theorem part_rms : scan (.fork initial deck) 15 f_rms 3 1937 1838 = true := by decide +kernel
theorem part_rm : scan (.fork initial deck) 16 f_rm 2 137 182 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmj
  · apply takeCell
    · decide +kernel
    · exact part_rmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rmr
  · apply takeCell
    · decide +kernel
    · exact part_rms

theorem part_rna : scan (.fork initial deck) 15 f_rna 3 147 1830 = true := by decide +kernel
theorem part_rnb : scan (.fork initial deck) 15 f_rnb 3 247 1831 = true := by decide +kernel
theorem part_rnc : scan (.fork initial deck) 15 f_rnc 3 347 1832 = true := by decide +kernel
theorem part_rnd : scan (.fork initial deck) 15 f_rnd 3 447 1833 = true := by decide +kernel
theorem part_rng : scan (.fork initial deck) 15 f_rng 3 747 1836 = true := by decide +kernel
theorem part_rnh : scan (.fork initial deck) 15 f_rnh 3 847 1837 = true := by decide +kernel
theorem part_rni : scan (.fork initial deck) 15 f_rni 3 947 1838 = true := by decide +kernel
theorem part_rnj : scan (.fork initial deck) 15 f_rnj 3 1047 1839 = true := by decide +kernel
theorem part_rnk : scan (.fork initial deck) 15 f_rnk 3 1147 1840 = true := by decide +kernel
theorem part_rnmbn : scan (.fork initial deck) 13 f_rnmbn 5 132347 184223 = true := by decide +kernel
theorem part_rnmbo : scan (.fork initial deck) 13 f_rnmbo 5 142347 184224 = true := by decide +kernel
theorem part_rnmb : scan (.fork initial deck) 14 f_rnmb 4 2347 18421 = true := by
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
    · exact part_rnmbn
  · apply takeCell
    · decide +kernel
    · exact part_rnmbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rnmc : scan (.fork initial deck) 14 f_rnmc 4 3347 18422 = true := by decide +kernel
theorem part_rnmd : scan (.fork initial deck) 14 f_rnmd 4 4347 18423 = true := by decide +kernel
theorem part_rnme : scan (.fork initial deck) 14 f_rnme 4 5347 18424 = true := by decide +kernel
theorem part_rnm : scan (.fork initial deck) 15 f_rnm 3 1347 1842 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rnmb
  · apply takeCell
    · decide +kernel
    · exact part_rnmc
  · apply takeCell
    · decide +kernel
    · exact part_rnmd
  · apply takeCell
    · decide +kernel
    · exact part_rnme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rnn : scan (.fork initial deck) 15 f_rnn 3 1447 1843 = true := by decide +kernel
theorem part_rno : scan (.fork initial deck) 15 f_rno 3 1547 1844 = true := by decide +kernel
theorem part_rnp : scan (.fork initial deck) 15 f_rnp 3 1647 1845 = true := by decide +kernel
theorem part_rnq : scan (.fork initial deck) 15 f_rnq 3 1747 1846 = true := by decide +kernel
theorem part_rnr : scan (.fork initial deck) 15 f_rnr 3 1847 1847 = true := by decide +kernel
theorem part_rns : scan (.fork initial deck) 15 f_rns 3 1947 1848 = true := by decide +kernel
theorem part_rn : scan (.fork initial deck) 16 f_rn 2 147 183 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rna
  · apply takeCell
    · decide +kernel
    · exact part_rnb
  · apply takeCell
    · decide +kernel
    · exact part_rnc
  · apply takeCell
    · decide +kernel
    · exact part_rnd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rng
  · apply takeCell
    · decide +kernel
    · exact part_rnh
  · apply takeCell
    · decide +kernel
    · exact part_rni
  · apply takeCell
    · decide +kernel
    · exact part_rnj
  · apply takeCell
    · decide +kernel
    · exact part_rnk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rnm
  · apply takeCell
    · decide +kernel
    · exact part_rnn
  · apply takeCell
    · decide +kernel
    · exact part_rno
  · apply takeCell
    · decide +kernel
    · exact part_rnp
  · apply takeCell
    · decide +kernel
    · exact part_rnq
  · apply takeCell
    · decide +kernel
    · exact part_rnr
  · apply takeCell
    · decide +kernel
    · exact part_rns

theorem part_rob : scan (.fork initial deck) 15 f_rob 3 257 1841 = true := by decide +kernel
theorem part_roc : scan (.fork initial deck) 15 f_roc 3 357 1842 = true := by decide +kernel
theorem part_rodha : scan (.fork initial deck) 13 f_rodha 5 7457 184370 = true := by decide +kernel
theorem part_rodhb : scan (.fork initial deck) 13 f_rodhb 5 17457 184371 = true := by decide +kernel
theorem part_rodhg : scan (.fork initial deck) 13 f_rodhg 5 67457 184376 = true := by decide +kernel
theorem part_rodh : scan (.fork initial deck) 14 f_rodh 4 7457 18437 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_rodha
  · apply takeCell
    · decide +kernel
    · exact part_rodhb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rodhg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rod : scan (.fork initial deck) 15 f_rod 3 457 1843 = true := by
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
    · exact part_rodh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rok : scan (.fork initial deck) 15 f_rok 3 1157 1850 = true := by decide +kernel
theorem part_rol : scan (.fork initial deck) 15 f_rol 3 1257 1851 = true := by decide +kernel
theorem part_romf : scan (.fork initial deck) 14 f_romf 4 6357 18525 = true := by decide +kernel
theorem part_romh : scan (.fork initial deck) 14 f_romh 4 8357 18527 = true := by decide +kernel
theorem part_romi : scan (.fork initial deck) 14 f_romi 4 9357 18528 = true := by decide +kernel
theorem part_romj : scan (.fork initial deck) 14 f_romj 4 10357 18529 = true := by decide +kernel
theorem part_romk : scan (.fork initial deck) 14 f_romk 4 11357 18530 = true := by decide +kernel
theorem part_romo : scan (.fork initial deck) 14 f_romo 4 15357 18534 = true := by decide +kernel
theorem part_rom : scan (.fork initial deck) 15 f_rom 3 1357 1852 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_romf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_romh
  · apply takeCell
    · decide +kernel
    · exact part_romi
  · apply takeCell
    · decide +kernel
    · exact part_romj
  · apply takeCell
    · decide +kernel
    · exact part_romk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_romo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ron : scan (.fork initial deck) 15 f_ron 3 1457 1853 = true := by decide +kernel
theorem part_roo : scan (.fork initial deck) 15 f_roo 3 1557 1854 = true := by decide +kernel
theorem part_rop : scan (.fork initial deck) 15 f_rop 3 1657 1855 = true := by decide +kernel
theorem part_roq : scan (.fork initial deck) 15 f_roq 3 1757 1856 = true := by decide +kernel
theorem part_ror : scan (.fork initial deck) 15 f_ror 3 1857 1857 = true := by decide +kernel
theorem part_ro : scan (.fork initial deck) 16 f_ro 2 157 184 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rob
  · apply takeCell
    · decide +kernel
    · exact part_roc
  · apply takeCell
    · decide +kernel
    · exact part_rod
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rok
  · apply takeCell
    · decide +kernel
    · exact part_rol
  · apply takeCell
    · decide +kernel
    · exact part_rom
  · apply takeCell
    · decide +kernel
    · exact part_ron
  · apply takeCell
    · decide +kernel
    · exact part_roo
  · apply takeCell
    · decide +kernel
    · exact part_rop
  · apply takeCell
    · decide +kernel
    · exact part_roq
  · apply takeCell
    · decide +kernel
    · exact part_ror
  · decide +kernel

theorem part_rph : scan (.fork initial deck) 15 f_rph 3 867 1857 = true := by decide +kernel
theorem part_rpi : scan (.fork initial deck) 15 f_rpi 3 967 1858 = true := by decide +kernel
theorem part_rpj : scan (.fork initial deck) 15 f_rpj 3 1067 1859 = true := by decide +kernel
theorem part_rpk : scan (.fork initial deck) 15 f_rpk 3 1167 1860 = true := by decide +kernel
theorem part_rpl : scan (.fork initial deck) 15 f_rpl 3 1267 1861 = true := by decide +kernel
theorem part_rpm : scan (.fork initial deck) 15 f_rpm 3 1367 1862 = true := by decide +kernel
theorem part_rpn : scan (.fork initial deck) 15 f_rpn 3 1467 1863 = true := by decide +kernel
theorem part_rpo : scan (.fork initial deck) 15 f_rpo 3 1567 1864 = true := by decide +kernel
theorem part_rpp : scan (.fork initial deck) 15 f_rpp 3 1667 1865 = true := by decide +kernel
theorem part_rpq : scan (.fork initial deck) 15 f_rpq 3 1767 1866 = true := by decide +kernel
theorem part_rp : scan (.fork initial deck) 16 f_rp 2 167 185 = true := by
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
    · exact part_rph
  · apply takeCell
    · decide +kernel
    · exact part_rpi
  · apply takeCell
    · decide +kernel
    · exact part_rpj
  · apply takeCell
    · decide +kernel
    · exact part_rpk
  · apply takeCell
    · decide +kernel
    · exact part_rpl
  · apply takeCell
    · decide +kernel
    · exact part_rpm
  · apply takeCell
    · decide +kernel
    · exact part_rpn
  · apply takeCell
    · decide +kernel
    · exact part_rpo
  · apply takeCell
    · decide +kernel
    · exact part_rpp
  · apply takeCell
    · decide +kernel
    · exact part_rpq
  · decide +kernel
  · decide +kernel

theorem part_rqc : scan (.fork initial deck) 15 f_rqc 3 377 1862 = true := by decide +kernel
theorem part_rqe : scan (.fork initial deck) 15 f_rqe 3 577 1864 = true := by decide +kernel
theorem part_rqf : scan (.fork initial deck) 15 f_rqf 3 677 1865 = true := by decide +kernel
theorem part_rqg : scan (.fork initial deck) 15 f_rqg 3 777 1866 = true := by decide +kernel
theorem part_rqh : scan (.fork initial deck) 15 f_rqh 3 877 1867 = true := by decide +kernel
theorem part_rqj : scan (.fork initial deck) 15 f_rqj 3 1077 1869 = true := by decide +kernel
theorem part_rqk : scan (.fork initial deck) 15 f_rqk 3 1177 1870 = true := by decide +kernel
theorem part_rqs : scan (.fork initial deck) 15 f_rqs 3 1977 1878 = true := by decide +kernel
theorem part_rq : scan (.fork initial deck) 16 f_rq 2 177 186 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rqc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rqe
  · apply takeCell
    · decide +kernel
    · exact part_rqf
  · apply takeCell
    · decide +kernel
    · exact part_rqg
  · apply takeCell
    · decide +kernel
    · exact part_rqh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rqj
  · apply takeCell
    · decide +kernel
    · exact part_rqk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rqs

theorem part_rrb : scan (.fork initial deck) 15 f_rrb 3 287 1871 = true := by decide +kernel
theorem part_rrf : scan (.fork initial deck) 15 f_rrf 3 687 1875 = true := by decide +kernel
theorem part_rrg : scan (.fork initial deck) 15 f_rrg 3 787 1876 = true := by decide +kernel
theorem part_rrhd : scan (.fork initial deck) 14 f_rrhd 4 3887 18773 = true := by decide +kernel
theorem part_rrhe : scan (.fork initial deck) 14 f_rrhe 4 4887 18774 = true := by decide +kernel
theorem part_rrh : scan (.fork initial deck) 15 f_rrh 3 887 1877 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrhd
  · apply takeCell
    · decide +kernel
    · exact part_rrhe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rrj : scan (.fork initial deck) 15 f_rrj 3 1087 1879 = true := by decide +kernel
theorem part_rrkb : scan (.fork initial deck) 14 f_rrkb 4 2187 18801 = true := by decide +kernel
theorem part_rrkc : scan (.fork initial deck) 14 f_rrkc 4 3187 18802 = true := by decide +kernel
theorem part_rrkl : scan (.fork initial deck) 14 f_rrkl 4 12187 18811 = true := by decide +kernel
theorem part_rrko : scan (.fork initial deck) 14 f_rrko 4 15187 18814 = true := by decide +kernel
theorem part_rrkphe : scan (.fork initial deck) 12 f_rrkphe 6 486187 1881574 = true := by decide +kernel
theorem part_rrkphh : scan (.fork initial deck) 12 f_rrkphh 6 786187 1881577 = true := by decide +kernel
theorem part_rrkph : scan (.fork initial deck) 13 f_rrkph 5 86187 188157 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrkphe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrkphh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rrkp : scan (.fork initial deck) 14 f_rrkp 4 16187 18815 = true := by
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
    · exact part_rrkph
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rrk : scan (.fork initial deck) 15 f_rrk 3 1187 1880 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrkb
  · apply takeCell
    · decide +kernel
    · exact part_rrkc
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
    · exact part_rrkl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrko
  · apply takeCell
    · decide +kernel
    · exact part_rrkp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_rro : scan (.fork initial deck) 15 f_rro 3 1587 1884 = true := by decide +kernel
theorem part_rr : scan (.fork initial deck) 16 f_rr 2 187 187 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrf
  · apply takeCell
    · decide +kernel
    · exact part_rrg
  · apply takeCell
    · decide +kernel
    · exact part_rrh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rrj
  · apply takeCell
    · decide +kernel
    · exact part_rrk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_rro
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_r : scan (.fork initial deck) 17 f_r 1 17 17 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ra
  · apply takeCell
    · decide +kernel
    · exact part_rb
  · apply takeCell
    · decide +kernel
    · exact part_rc
  · apply takeCell
    · decide +kernel
    · exact part_rd
  · apply takeCell
    · decide +kernel
    · exact part_re
  · apply takeCell
    · decide +kernel
    · exact part_rf
  · apply takeCell
    · decide +kernel
    · exact part_rg
  · apply takeCell
    · decide +kernel
    · exact part_rh
  · apply takeCell
    · decide +kernel
    · exact part_ri
  · apply takeCell
    · decide +kernel
    · exact part_rj
  · apply takeCell
    · decide +kernel
    · exact part_rk
  · apply takeCell
    · decide +kernel
    · exact part_rl
  · apply takeCell
    · decide +kernel
    · exact part_rm
  · apply takeCell
    · decide +kernel
    · exact part_rn
  · apply takeCell
    · decide +kernel
    · exact part_ro
  · apply takeCell
    · decide +kernel
    · exact part_rp
  · apply takeCell
    · decide +kernel
    · exact part_rq
  · apply takeCell
    · decide +kernel
    · exact part_rr
  · decide +kernel

end FourPhase.Prefix.Exacts
