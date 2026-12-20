import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_jab : scan (.fork initial deck) 15 f_jab 3 109 901 = true := by decide +kernel
theorem part_jac : scan (.fork initial deck) 15 f_jac 3 209 902 = true := by decide +kernel
theorem part_jad : scan (.fork initial deck) 15 f_jad 3 309 903 = true := by decide +kernel
theorem part_jaf : scan (.fork initial deck) 15 f_jaf 3 509 905 = true := by decide +kernel
theorem part_jag : scan (.fork initial deck) 15 f_jag 3 609 906 = true := by decide +kernel
theorem part_jah : scan (.fork initial deck) 15 f_jah 3 709 907 = true := by decide +kernel
theorem part_jai : scan (.fork initial deck) 15 f_jai 3 809 908 = true := by decide +kernel
theorem part_jaj : scan (.fork initial deck) 15 f_jaj 3 909 909 = true := by decide +kernel
theorem part_jak : scan (.fork initial deck) 15 f_jak 3 1009 910 = true := by decide +kernel
theorem part_jan : scan (.fork initial deck) 15 f_jan 3 1309 913 = true := by decide +kernel
theorem part_jao : scan (.fork initial deck) 15 f_jao 3 1409 914 = true := by decide +kernel
theorem part_jar : scan (.fork initial deck) 15 f_jar 3 1709 917 = true := by decide +kernel
theorem part_jas : scan (.fork initial deck) 15 f_jas 3 1809 918 = true := by decide +kernel
theorem part_ja : scan (.fork initial deck) 16 f_ja 2 9 90 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jab
  · apply takeCell
    · decide +kernel
    · exact part_jac
  · apply takeCell
    · decide +kernel
    · exact part_jad
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jaf
  · apply takeCell
    · decide +kernel
    · exact part_jag
  · apply takeCell
    · decide +kernel
    · exact part_jah
  · apply takeCell
    · decide +kernel
    · exact part_jai
  · apply takeCell
    · decide +kernel
    · exact part_jaj
  · apply takeCell
    · decide +kernel
    · exact part_jak
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jan
  · apply takeCell
    · decide +kernel
    · exact part_jao
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jar
  · apply takeCell
    · decide +kernel
    · exact part_jas

theorem part_jbbh : scan (.fork initial deck) 14 f_jbbh 4 7119 9117 = true := by decide +kernel
theorem part_jbbj : scan (.fork initial deck) 14 f_jbbj 4 9119 9119 = true := by decide +kernel
theorem part_jbbl : scan (.fork initial deck) 14 f_jbbl 4 11119 9121 = true := by decide +kernel
theorem part_jbbr : scan (.fork initial deck) 14 f_jbbr 4 17119 9127 = true := by decide +kernel
theorem part_jbbs : scan (.fork initial deck) 14 f_jbbs 4 18119 9128 = true := by decide +kernel
theorem part_jbb : scan (.fork initial deck) 15 f_jbb 3 119 911 = true := by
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
    · exact part_jbbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbbj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbbl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbbr
  · apply takeCell
    · decide +kernel
    · exact part_jbbs

theorem part_jbc : scan (.fork initial deck) 15 f_jbc 3 219 912 = true := by decide +kernel
theorem part_jbf : scan (.fork initial deck) 15 f_jbf 3 519 915 = true := by decide +kernel
theorem part_jbg : scan (.fork initial deck) 15 f_jbg 3 619 916 = true := by decide +kernel
theorem part_jbh : scan (.fork initial deck) 15 f_jbh 3 719 917 = true := by decide +kernel
theorem part_jbi : scan (.fork initial deck) 15 f_jbi 3 819 918 = true := by decide +kernel
theorem part_jbj : scan (.fork initial deck) 15 f_jbj 3 919 919 = true := by decide +kernel
theorem part_jbkd : scan (.fork initial deck) 14 f_jbkd 4 4019 9203 = true := by decide +kernel
theorem part_jbkf : scan (.fork initial deck) 14 f_jbkf 4 6019 9205 = true := by decide +kernel
theorem part_jbkg : scan (.fork initial deck) 14 f_jbkg 4 7019 9206 = true := by decide +kernel
theorem part_jbkh : scan (.fork initial deck) 14 f_jbkh 4 8019 9207 = true := by decide +kernel
theorem part_jbki : scan (.fork initial deck) 14 f_jbki 4 9019 9208 = true := by decide +kernel
theorem part_jbkk : scan (.fork initial deck) 14 f_jbkk 4 11019 9210 = true := by decide +kernel
theorem part_jbkl : scan (.fork initial deck) 14 f_jbkl 4 12019 9211 = true := by decide +kernel
theorem part_jbkm : scan (.fork initial deck) 14 f_jbkm 4 13019 9212 = true := by decide +kernel
theorem part_jbko : scan (.fork initial deck) 14 f_jbko 4 15019 9214 = true := by decide +kernel
theorem part_jbkq : scan (.fork initial deck) 14 f_jbkq 4 17019 9216 = true := by decide +kernel
theorem part_jbkr : scan (.fork initial deck) 14 f_jbkr 4 18019 9217 = true := by decide +kernel
theorem part_jbk : scan (.fork initial deck) 15 f_jbk 3 1019 920 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbkd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbkf
  · apply takeCell
    · decide +kernel
    · exact part_jbkg
  · apply takeCell
    · decide +kernel
    · exact part_jbkh
  · apply takeCell
    · decide +kernel
    · exact part_jbki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbkk
  · apply takeCell
    · decide +kernel
    · exact part_jbkl
  · apply takeCell
    · decide +kernel
    · exact part_jbkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbkq
  · apply takeCell
    · decide +kernel
    · exact part_jbkr
  · decide +kernel

theorem part_jbl : scan (.fork initial deck) 15 f_jbl 3 1119 921 = true := by decide +kernel
theorem part_jbmc : scan (.fork initial deck) 14 f_jbmc 4 3219 9222 = true := by decide +kernel
theorem part_jbmd : scan (.fork initial deck) 14 f_jbmd 4 4219 9223 = true := by decide +kernel
theorem part_jbmj : scan (.fork initial deck) 14 f_jbmj 4 10219 9229 = true := by decide +kernel
theorem part_jbmk : scan (.fork initial deck) 14 f_jbmk 4 11219 9230 = true := by decide +kernel
theorem part_jbml : scan (.fork initial deck) 14 f_jbml 4 12219 9231 = true := by decide +kernel
theorem part_jbmm : scan (.fork initial deck) 14 f_jbmm 4 13219 9232 = true := by decide +kernel
theorem part_jbmob : scan (.fork initial deck) 13 f_jbmob 5 25219 92341 = true := by decide +kernel
theorem part_jbmod : scan (.fork initial deck) 13 f_jbmod 5 45219 92343 = true := by decide +kernel
theorem part_jbmoh : scan (.fork initial deck) 13 f_jbmoh 5 85219 92347 = true := by decide +kernel
theorem part_jbmol : scan (.fork initial deck) 13 f_jbmol 5 125219 92351 = true := by decide +kernel
theorem part_jbmom : scan (.fork initial deck) 13 f_jbmom 5 135219 92352 = true := by decide +kernel
theorem part_jbmo : scan (.fork initial deck) 14 f_jbmo 4 15219 9234 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmob
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmod
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmoh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmol
  · apply takeCell
    · decide +kernel
    · exact part_jbmom
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jbmp : scan (.fork initial deck) 14 f_jbmp 4 16219 9235 = true := by decide +kernel
theorem part_jbms : scan (.fork initial deck) 14 f_jbms 4 19219 9238 = true := by decide +kernel
theorem part_jbm : scan (.fork initial deck) 15 f_jbm 3 1219 922 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmc
  · apply takeCell
    · decide +kernel
    · exact part_jbmd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmj
  · apply takeCell
    · decide +kernel
    · exact part_jbmk
  · apply takeCell
    · decide +kernel
    · exact part_jbml
  · apply takeCell
    · decide +kernel
    · exact part_jbmm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbmo
  · apply takeCell
    · decide +kernel
    · exact part_jbmp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbms

theorem part_jbnb : scan (.fork initial deck) 14 f_jbnb 4 2319 9231 = true := by decide +kernel
theorem part_jbnd : scan (.fork initial deck) 14 f_jbnd 4 4319 9233 = true := by decide +kernel
theorem part_jbne : scan (.fork initial deck) 14 f_jbne 4 5319 9234 = true := by decide +kernel
theorem part_jbnj : scan (.fork initial deck) 14 f_jbnj 4 10319 9239 = true := by decide +kernel
theorem part_jbnn : scan (.fork initial deck) 14 f_jbnn 4 14319 9243 = true := by decide +kernel
theorem part_jbn : scan (.fork initial deck) 15 f_jbn 3 1319 923 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbnb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbnd
  · apply takeCell
    · decide +kernel
    · exact part_jbne
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jbo : scan (.fork initial deck) 15 f_jbo 3 1419 924 = true := by decide +kernel
theorem part_jbr : scan (.fork initial deck) 15 f_jbr 3 1719 927 = true := by decide +kernel
theorem part_jbs : scan (.fork initial deck) 15 f_jbs 3 1819 928 = true := by decide +kernel
theorem part_jb : scan (.fork initial deck) 16 f_jb 2 19 91 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbb
  · apply takeCell
    · decide +kernel
    · exact part_jbc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbf
  · apply takeCell
    · decide +kernel
    · exact part_jbg
  · apply takeCell
    · decide +kernel
    · exact part_jbh
  · apply takeCell
    · decide +kernel
    · exact part_jbi
  · apply takeCell
    · decide +kernel
    · exact part_jbj
  · apply takeCell
    · decide +kernel
    · exact part_jbk
  · apply takeCell
    · decide +kernel
    · exact part_jbl
  · apply takeCell
    · decide +kernel
    · exact part_jbm
  · apply takeCell
    · decide +kernel
    · exact part_jbn
  · apply takeCell
    · decide +kernel
    · exact part_jbo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jbr
  · apply takeCell
    · decide +kernel
    · exact part_jbs

theorem part_jch : scan (.fork initial deck) 15 f_jch 3 729 927 = true := by decide +kernel
theorem part_jci : scan (.fork initial deck) 15 f_jci 3 829 928 = true := by decide +kernel
theorem part_jcje : scan (.fork initial deck) 14 f_jcje 4 4929 9294 = true := by decide +kernel
theorem part_jcji : scan (.fork initial deck) 14 f_jcji 4 8929 9298 = true := by decide +kernel
theorem part_jcjl : scan (.fork initial deck) 14 f_jcjl 4 11929 9301 = true := by decide +kernel
theorem part_jcjm : scan (.fork initial deck) 14 f_jcjm 4 12929 9302 = true := by decide +kernel
theorem part_jcjo : scan (.fork initial deck) 14 f_jcjo 4 14929 9304 = true := by decide +kernel
theorem part_jcj : scan (.fork initial deck) 15 f_jcj 3 929 929 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcji
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcjl
  · apply takeCell
    · decide +kernel
    · exact part_jcjm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jco : scan (.fork initial deck) 15 f_jco 3 1429 934 = true := by decide +kernel
theorem part_jcpa : scan (.fork initial deck) 14 f_jcpa 4 1529 9350 = true := by decide +kernel
theorem part_jcpf : scan (.fork initial deck) 14 f_jcpf 4 6529 9355 = true := by decide +kernel
theorem part_jcpg : scan (.fork initial deck) 14 f_jcpg 4 7529 9356 = true := by decide +kernel
theorem part_jcpi : scan (.fork initial deck) 14 f_jcpi 4 9529 9358 = true := by decide +kernel
theorem part_jcpj : scan (.fork initial deck) 14 f_jcpj 4 10529 9359 = true := by decide +kernel
theorem part_jcpl : scan (.fork initial deck) 14 f_jcpl 4 12529 9361 = true := by decide +kernel
theorem part_jcp : scan (.fork initial deck) 15 f_jcp 3 1529 935 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jcpa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcpf
  · apply takeCell
    · decide +kernel
    · exact part_jcpg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcpi
  · apply takeCell
    · decide +kernel
    · exact part_jcpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcpl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jcr : scan (.fork initial deck) 15 f_jcr 3 1729 937 = true := by decide +kernel
theorem part_jcs : scan (.fork initial deck) 15 f_jcs 3 1829 938 = true := by decide +kernel
theorem part_jc : scan (.fork initial deck) 16 f_jc 2 29 92 = true := by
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
    · exact part_jch
  · apply takeCell
    · decide +kernel
    · exact part_jci
  · apply takeCell
    · decide +kernel
    · exact part_jcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jco
  · apply takeCell
    · decide +kernel
    · exact part_jcp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jcr
  · apply takeCell
    · decide +kernel
    · exact part_jcs

theorem part_jdaa : scan (.fork initial deck) 14 f_jdaa 4 39 9300 = true := by decide +kernel
theorem part_jdab : scan (.fork initial deck) 14 f_jdab 4 1039 9301 = true := by decide +kernel
theorem part_jdac : scan (.fork initial deck) 14 f_jdac 4 2039 9302 = true := by decide +kernel
theorem part_jdae : scan (.fork initial deck) 14 f_jdae 4 4039 9304 = true := by decide +kernel
theorem part_jdaf : scan (.fork initial deck) 14 f_jdaf 4 5039 9305 = true := by decide +kernel
theorem part_jdag : scan (.fork initial deck) 14 f_jdag 4 6039 9306 = true := by decide +kernel
theorem part_jda : scan (.fork initial deck) 15 f_jda 3 39 930 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jdaa
  · apply takeCell
    · decide +kernel
    · exact part_jdab
  · apply takeCell
    · decide +kernel
    · exact part_jdac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jdae
  · apply takeCell
    · decide +kernel
    · exact part_jdaf
  · apply takeCell
    · decide +kernel
    · exact part_jdag
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jdb : scan (.fork initial deck) 15 f_jdb 3 139 931 = true := by decide +kernel
theorem part_jdc : scan (.fork initial deck) 15 f_jdc 3 239 932 = true := by decide +kernel
theorem part_jddi : scan (.fork initial deck) 14 f_jddi 4 8339 9338 = true := by decide +kernel
theorem part_jddj : scan (.fork initial deck) 14 f_jddj 4 9339 9339 = true := by decide +kernel
theorem part_jddl : scan (.fork initial deck) 14 f_jddl 4 11339 9341 = true := by decide +kernel
theorem part_jddn : scan (.fork initial deck) 14 f_jddn 4 13339 9343 = true := by decide +kernel
theorem part_jddp : scan (.fork initial deck) 14 f_jddp 4 15339 9345 = true := by decide +kernel
theorem part_jddr : scan (.fork initial deck) 14 f_jddr 4 17339 9347 = true := by decide +kernel
theorem part_jdds : scan (.fork initial deck) 14 f_jdds 4 18339 9348 = true := by decide +kernel
theorem part_jdd : scan (.fork initial deck) 15 f_jdd 3 339 933 = true := by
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
    · exact part_jddi
  · apply takeCell
    · decide +kernel
    · exact part_jddj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jddl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jddn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jddp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jddr
  · apply takeCell
    · decide +kernel
    · exact part_jdds

theorem part_jdea : scan (.fork initial deck) 14 f_jdea 4 439 9340 = true := by decide +kernel
theorem part_jdee : scan (.fork initial deck) 14 f_jdee 4 4439 9344 = true := by decide +kernel
theorem part_jdef : scan (.fork initial deck) 14 f_jdef 4 5439 9345 = true := by decide +kernel
theorem part_jdeg : scan (.fork initial deck) 14 f_jdeg 4 6439 9346 = true := by decide +kernel
theorem part_jdei : scan (.fork initial deck) 14 f_jdei 4 8439 9348 = true := by decide +kernel
theorem part_jdej : scan (.fork initial deck) 14 f_jdej 4 9439 9349 = true := by decide +kernel
theorem part_jde : scan (.fork initial deck) 15 f_jde 3 439 934 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jdea
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jdee
  · apply takeCell
    · decide +kernel
    · exact part_jdef
  · apply takeCell
    · decide +kernel
    · exact part_jdeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jdei
  · apply takeCell
    · decide +kernel
    · exact part_jdej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jdf : scan (.fork initial deck) 15 f_jdf 3 539 935 = true := by decide +kernel
theorem part_jdga : scan (.fork initial deck) 14 f_jdga 4 639 9360 = true := by decide +kernel
theorem part_jdgi : scan (.fork initial deck) 14 f_jdgi 4 8639 9368 = true := by decide +kernel
theorem part_jdg : scan (.fork initial deck) 15 f_jdg 3 639 936 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jdga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jdgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jdh : scan (.fork initial deck) 15 f_jdh 3 739 937 = true := by decide +kernel
theorem part_jdi : scan (.fork initial deck) 15 f_jdi 3 839 938 = true := by decide +kernel
theorem part_jdm : scan (.fork initial deck) 15 f_jdm 3 1239 942 = true := by decide +kernel
theorem part_jdo : scan (.fork initial deck) 15 f_jdo 3 1439 944 = true := by decide +kernel
theorem part_jd : scan (.fork initial deck) 16 f_jd 2 39 93 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jda
  · apply takeCell
    · decide +kernel
    · exact part_jdb
  · apply takeCell
    · decide +kernel
    · exact part_jdc
  · apply takeCell
    · decide +kernel
    · exact part_jdd
  · apply takeCell
    · decide +kernel
    · exact part_jde
  · apply takeCell
    · decide +kernel
    · exact part_jdf
  · apply takeCell
    · decide +kernel
    · exact part_jdg
  · apply takeCell
    · decide +kernel
    · exact part_jdh
  · apply takeCell
    · decide +kernel
    · exact part_jdi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jdm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jdo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jeb : scan (.fork initial deck) 15 f_jeb 3 149 941 = true := by decide +kernel
theorem part_jec : scan (.fork initial deck) 15 f_jec 3 249 942 = true := by decide +kernel
theorem part_jeg : scan (.fork initial deck) 15 f_jeg 3 649 946 = true := by decide +kernel
theorem part_jejd : scan (.fork initial deck) 14 f_jejd 4 3949 9493 = true := by decide +kernel
theorem part_jeje : scan (.fork initial deck) 14 f_jeje 4 4949 9494 = true := by decide +kernel
theorem part_jejg : scan (.fork initial deck) 14 f_jejg 4 6949 9496 = true := by decide +kernel
theorem part_jejh : scan (.fork initial deck) 14 f_jejh 4 7949 9497 = true := by decide +kernel
theorem part_jejj : scan (.fork initial deck) 14 f_jejj 4 9949 9499 = true := by decide +kernel
theorem part_jejl : scan (.fork initial deck) 14 f_jejl 4 11949 9501 = true := by decide +kernel
theorem part_jejq : scan (.fork initial deck) 14 f_jejq 4 16949 9506 = true := by decide +kernel
theorem part_jej : scan (.fork initial deck) 15 f_jej 3 949 949 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jejd
  · apply takeCell
    · decide +kernel
    · exact part_jeje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jejg
  · apply takeCell
    · decide +kernel
    · exact part_jejh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jejj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jejl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jejq
  · decide +kernel
  · decide +kernel

theorem part_jen : scan (.fork initial deck) 15 f_jen 3 1349 953 = true := by decide +kernel
theorem part_jeo : scan (.fork initial deck) 15 f_jeo 3 1449 954 = true := by decide +kernel
theorem part_jep : scan (.fork initial deck) 15 f_jep 3 1549 955 = true := by decide +kernel
theorem part_jeq : scan (.fork initial deck) 15 f_jeq 3 1649 956 = true := by decide +kernel
theorem part_jera : scan (.fork initial deck) 14 f_jera 4 1749 9570 = true := by decide +kernel
theorem part_jerb : scan (.fork initial deck) 14 f_jerb 4 2749 9571 = true := by decide +kernel
theorem part_jeri : scan (.fork initial deck) 14 f_jeri 4 9749 9578 = true := by decide +kernel
theorem part_jerj : scan (.fork initial deck) 14 f_jerj 4 10749 9579 = true := by decide +kernel
theorem part_jerk : scan (.fork initial deck) 14 f_jerk 4 11749 9580 = true := by decide +kernel
theorem part_jerl : scan (.fork initial deck) 14 f_jerl 4 12749 9581 = true := by decide +kernel
theorem part_jer : scan (.fork initial deck) 15 f_jer 3 1749 957 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jera
  · apply takeCell
    · decide +kernel
    · exact part_jerb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jeri
  · apply takeCell
    · decide +kernel
    · exact part_jerj
  · apply takeCell
    · decide +kernel
    · exact part_jerk
  · apply takeCell
    · decide +kernel
    · exact part_jerl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jes : scan (.fork initial deck) 15 f_jes 3 1849 958 = true := by decide +kernel
theorem part_je : scan (.fork initial deck) 16 f_je 2 49 94 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jeb
  · apply takeCell
    · decide +kernel
    · exact part_jec
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jeg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jen
  · apply takeCell
    · decide +kernel
    · exact part_jeo
  · apply takeCell
    · decide +kernel
    · exact part_jep
  · apply takeCell
    · decide +kernel
    · exact part_jeq
  · apply takeCell
    · decide +kernel
    · exact part_jer
  · apply takeCell
    · decide +kernel
    · exact part_jes

theorem part_jfaa : scan (.fork initial deck) 14 f_jfaa 4 59 9500 = true := by decide +kernel
theorem part_jfab : scan (.fork initial deck) 14 f_jfab 4 1059 9501 = true := by decide +kernel
theorem part_jfac : scan (.fork initial deck) 14 f_jfac 4 2059 9502 = true := by decide +kernel
theorem part_jfad : scan (.fork initial deck) 14 f_jfad 4 3059 9503 = true := by decide +kernel
theorem part_jfag : scan (.fork initial deck) 14 f_jfag 4 6059 9506 = true := by decide +kernel
theorem part_jfai : scan (.fork initial deck) 14 f_jfai 4 8059 9508 = true := by decide +kernel
theorem part_jfaj : scan (.fork initial deck) 14 f_jfaj 4 9059 9509 = true := by decide +kernel
theorem part_jfa : scan (.fork initial deck) 15 f_jfa 3 59 950 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jfaa
  · apply takeCell
    · decide +kernel
    · exact part_jfab
  · apply takeCell
    · decide +kernel
    · exact part_jfac
  · apply takeCell
    · decide +kernel
    · exact part_jfad
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfai
  · apply takeCell
    · decide +kernel
    · exact part_jfaj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jfb : scan (.fork initial deck) 15 f_jfb 3 159 951 = true := by decide +kernel
theorem part_jfc : scan (.fork initial deck) 15 f_jfc 3 259 952 = true := by decide +kernel
theorem part_jfe : scan (.fork initial deck) 15 f_jfe 3 459 954 = true := by decide +kernel
theorem part_jffc : scan (.fork initial deck) 14 f_jffc 4 2559 9552 = true := by decide +kernel
theorem part_jfff : scan (.fork initial deck) 14 f_jfff 4 5559 9555 = true := by decide +kernel
theorem part_jffg : scan (.fork initial deck) 14 f_jffg 4 6559 9556 = true := by decide +kernel
theorem part_jffi : scan (.fork initial deck) 14 f_jffi 4 8559 9558 = true := by decide +kernel
theorem part_jffj : scan (.fork initial deck) 14 f_jffj 4 9559 9559 = true := by decide +kernel
theorem part_jffk : scan (.fork initial deck) 14 f_jffk 4 10559 9560 = true := by decide +kernel
theorem part_jffr : scan (.fork initial deck) 14 f_jffr 4 17559 9567 = true := by decide +kernel
theorem part_jffs : scan (.fork initial deck) 14 f_jffs 4 18559 9568 = true := by decide +kernel
theorem part_jff : scan (.fork initial deck) 15 f_jff 3 559 955 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jffc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfff
  · apply takeCell
    · decide +kernel
    · exact part_jffg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jffi
  · apply takeCell
    · decide +kernel
    · exact part_jffj
  · apply takeCell
    · decide +kernel
    · exact part_jffk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jffr
  · apply takeCell
    · decide +kernel
    · exact part_jffs

theorem part_jfgb : scan (.fork initial deck) 14 f_jfgb 4 1659 9561 = true := by decide +kernel
theorem part_jfgg : scan (.fork initial deck) 14 f_jfgg 4 6659 9566 = true := by decide +kernel
theorem part_jfgh : scan (.fork initial deck) 14 f_jfgh 4 7659 9567 = true := by decide +kernel
theorem part_jfgi : scan (.fork initial deck) 14 f_jfgi 4 8659 9568 = true := by decide +kernel
theorem part_jfgo : scan (.fork initial deck) 14 f_jfgo 4 14659 9574 = true := by decide +kernel
theorem part_jfg : scan (.fork initial deck) 15 f_jfg 3 659 956 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfgb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfgg
  · apply takeCell
    · decide +kernel
    · exact part_jfgh
  · apply takeCell
    · decide +kernel
    · exact part_jfgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfgo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jfh : scan (.fork initial deck) 15 f_jfh 3 759 957 = true := by decide +kernel
theorem part_jfie : scan (.fork initial deck) 14 f_jfie 4 4859 9584 = true := by decide +kernel
theorem part_jfik : scan (.fork initial deck) 14 f_jfik 4 10859 9590 = true := by decide +kernel
theorem part_jfil : scan (.fork initial deck) 14 f_jfil 4 11859 9591 = true := by decide +kernel
theorem part_jfiq : scan (.fork initial deck) 14 f_jfiq 4 16859 9596 = true := by decide +kernel
theorem part_jfi : scan (.fork initial deck) 15 f_jfi 3 859 958 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfik
  · apply takeCell
    · decide +kernel
    · exact part_jfil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfiq
  · decide +kernel
  · decide +kernel

theorem part_jfjc : scan (.fork initial deck) 14 f_jfjc 4 2959 9592 = true := by decide +kernel
theorem part_jfjf : scan (.fork initial deck) 14 f_jfjf 4 5959 9595 = true := by decide +kernel
theorem part_jfjg : scan (.fork initial deck) 14 f_jfjg 4 6959 9596 = true := by decide +kernel
theorem part_jfjh : scan (.fork initial deck) 14 f_jfjh 4 7959 9597 = true := by decide +kernel
theorem part_jfji : scan (.fork initial deck) 14 f_jfji 4 8959 9598 = true := by decide +kernel
theorem part_jfjj : scan (.fork initial deck) 14 f_jfjj 4 9959 9599 = true := by decide +kernel
theorem part_jfj : scan (.fork initial deck) 15 f_jfj 3 959 959 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfjf
  · apply takeCell
    · decide +kernel
    · exact part_jfjg
  · apply takeCell
    · decide +kernel
    · exact part_jfjh
  · apply takeCell
    · decide +kernel
    · exact part_jfji
  · apply takeCell
    · decide +kernel
    · exact part_jfjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jfk : scan (.fork initial deck) 15 f_jfk 3 1059 960 = true := by decide +kernel
theorem part_jfl : scan (.fork initial deck) 15 f_jfl 3 1159 961 = true := by decide +kernel
theorem part_jfm : scan (.fork initial deck) 15 f_jfm 3 1259 962 = true := by decide +kernel
theorem part_jfn : scan (.fork initial deck) 15 f_jfn 3 1359 963 = true := by decide +kernel
theorem part_jfoa : scan (.fork initial deck) 14 f_jfoa 4 1459 9640 = true := by decide +kernel
theorem part_jfoh : scan (.fork initial deck) 14 f_jfoh 4 8459 9647 = true := by decide +kernel
theorem part_jfoi : scan (.fork initial deck) 14 f_jfoi 4 9459 9648 = true := by decide +kernel
theorem part_jfol : scan (.fork initial deck) 14 f_jfol 4 12459 9651 = true := by decide +kernel
theorem part_jfon : scan (.fork initial deck) 14 f_jfon 4 14459 9653 = true := by decide +kernel
theorem part_jfoo : scan (.fork initial deck) 14 f_jfoo 4 15459 9654 = true := by decide +kernel
theorem part_jfo : scan (.fork initial deck) 15 f_jfo 3 1459 964 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jfoa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfoh
  · apply takeCell
    · decide +kernel
    · exact part_jfoi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfol
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfon
  · apply takeCell
    · decide +kernel
    · exact part_jfoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jfpj : scan (.fork initial deck) 14 f_jfpj 4 10559 9659 = true := by decide +kernel
theorem part_jfpk : scan (.fork initial deck) 14 f_jfpk 4 11559 9660 = true := by decide +kernel
theorem part_jfpl : scan (.fork initial deck) 14 f_jfpl 4 12559 9661 = true := by decide +kernel
theorem part_jfpm : scan (.fork initial deck) 14 f_jfpm 4 13559 9662 = true := by decide +kernel
theorem part_jfp : scan (.fork initial deck) 15 f_jfp 3 1559 965 = true := by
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
    · exact part_jfpj
  · apply takeCell
    · decide +kernel
    · exact part_jfpk
  · apply takeCell
    · decide +kernel
    · exact part_jfpl
  · apply takeCell
    · decide +kernel
    · exact part_jfpm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jfqaa : scan (.fork initial deck) 13 f_jfqaa 5 1659 96600 = true := by decide +kernel
theorem part_jfqaj : scan (.fork initial deck) 13 f_jfqaj 5 91659 96609 = true := by decide +kernel
theorem part_jfqaq : scan (.fork initial deck) 13 f_jfqaq 5 161659 96616 = true := by decide +kernel
theorem part_jfqas : scan (.fork initial deck) 13 f_jfqas 5 181659 96618 = true := by decide +kernel
theorem part_jfqa : scan (.fork initial deck) 14 f_jfqa 4 1659 9660 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jfqaa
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
    · exact part_jfqaj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfqaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfqas

theorem part_jfqb : scan (.fork initial deck) 14 f_jfqb 4 2659 9661 = true := by decide +kernel
theorem part_jfqc : scan (.fork initial deck) 14 f_jfqc 4 3659 9662 = true := by decide +kernel
theorem part_jfqd : scan (.fork initial deck) 14 f_jfqd 4 4659 9663 = true := by decide +kernel
theorem part_jfqh : scan (.fork initial deck) 14 f_jfqh 4 8659 9667 = true := by decide +kernel
theorem part_jfqk : scan (.fork initial deck) 14 f_jfqk 4 11659 9670 = true := by decide +kernel
theorem part_jfq : scan (.fork initial deck) 15 f_jfq 3 1659 966 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jfqa
  · apply takeCell
    · decide +kernel
    · exact part_jfqb
  · apply takeCell
    · decide +kernel
    · exact part_jfqc
  · apply takeCell
    · decide +kernel
    · exact part_jfqd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfqh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfqk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jfr : scan (.fork initial deck) 15 f_jfr 3 1759 967 = true := by decide +kernel
theorem part_jfs : scan (.fork initial deck) 15 f_jfs 3 1859 968 = true := by decide +kernel
theorem part_jf : scan (.fork initial deck) 16 f_jf 2 59 95 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jfa
  · apply takeCell
    · decide +kernel
    · exact part_jfb
  · apply takeCell
    · decide +kernel
    · exact part_jfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jfe
  · apply takeCell
    · decide +kernel
    · exact part_jff
  · apply takeCell
    · decide +kernel
    · exact part_jfg
  · apply takeCell
    · decide +kernel
    · exact part_jfh
  · apply takeCell
    · decide +kernel
    · exact part_jfi
  · apply takeCell
    · decide +kernel
    · exact part_jfj
  · apply takeCell
    · decide +kernel
    · exact part_jfk
  · apply takeCell
    · decide +kernel
    · exact part_jfl
  · apply takeCell
    · decide +kernel
    · exact part_jfm
  · apply takeCell
    · decide +kernel
    · exact part_jfn
  · apply takeCell
    · decide +kernel
    · exact part_jfo
  · apply takeCell
    · decide +kernel
    · exact part_jfp
  · apply takeCell
    · decide +kernel
    · exact part_jfq
  · apply takeCell
    · decide +kernel
    · exact part_jfr
  · apply takeCell
    · decide +kernel
    · exact part_jfs

theorem part_jgb : scan (.fork initial deck) 15 f_jgb 3 169 961 = true := by decide +kernel
theorem part_jgcg : scan (.fork initial deck) 14 f_jgcg 4 6269 9626 = true := by decide +kernel
theorem part_jgch : scan (.fork initial deck) 14 f_jgch 4 7269 9627 = true := by decide +kernel
theorem part_jgci : scan (.fork initial deck) 14 f_jgci 4 8269 9628 = true := by decide +kernel
theorem part_jgcj : scan (.fork initial deck) 14 f_jgcj 4 9269 9629 = true := by decide +kernel
theorem part_jgco : scan (.fork initial deck) 14 f_jgco 4 14269 9634 = true := by decide +kernel
theorem part_jgcp : scan (.fork initial deck) 14 f_jgcp 4 15269 9635 = true := by decide +kernel
theorem part_jgcq : scan (.fork initial deck) 14 f_jgcq 4 16269 9636 = true := by decide +kernel
theorem part_jgcr : scan (.fork initial deck) 14 f_jgcr 4 17269 9637 = true := by decide +kernel
theorem part_jgc : scan (.fork initial deck) 15 f_jgc 3 269 962 = true := by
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
    · exact part_jgcg
  · apply takeCell
    · decide +kernel
    · exact part_jgch
  · apply takeCell
    · decide +kernel
    · exact part_jgci
  · apply takeCell
    · decide +kernel
    · exact part_jgcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgco
  · apply takeCell
    · decide +kernel
    · exact part_jgcp
  · apply takeCell
    · decide +kernel
    · exact part_jgcq
  · apply takeCell
    · decide +kernel
    · exact part_jgcr
  · decide +kernel

theorem part_jgdd : scan (.fork initial deck) 14 f_jgdd 4 3369 9633 = true := by decide +kernel
theorem part_jgde : scan (.fork initial deck) 14 f_jgde 4 4369 9634 = true := by decide +kernel
theorem part_jgdg : scan (.fork initial deck) 14 f_jgdg 4 6369 9636 = true := by decide +kernel
theorem part_jgdl : scan (.fork initial deck) 14 f_jgdl 4 11369 9641 = true := by decide +kernel
theorem part_jgdm : scan (.fork initial deck) 14 f_jgdm 4 12369 9642 = true := by decide +kernel
theorem part_jgdn : scan (.fork initial deck) 14 f_jgdn 4 13369 9643 = true := by decide +kernel
theorem part_jgd : scan (.fork initial deck) 15 f_jgd 3 369 963 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgdd
  · apply takeCell
    · decide +kernel
    · exact part_jgde
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgdg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgdl
  · apply takeCell
    · decide +kernel
    · exact part_jgdm
  · apply takeCell
    · decide +kernel
    · exact part_jgdn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jgea : scan (.fork initial deck) 14 f_jgea 4 469 9640 = true := by decide +kernel
theorem part_jgeb : scan (.fork initial deck) 14 f_jgeb 4 1469 9641 = true := by decide +kernel
theorem part_jgei : scan (.fork initial deck) 14 f_jgei 4 8469 9648 = true := by decide +kernel
theorem part_jgej : scan (.fork initial deck) 14 f_jgej 4 9469 9649 = true := by decide +kernel
theorem part_jge : scan (.fork initial deck) 15 f_jge 3 469 964 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jgea
  · apply takeCell
    · decide +kernel
    · exact part_jgeb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgei
  · apply takeCell
    · decide +kernel
    · exact part_jgej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jgf : scan (.fork initial deck) 15 f_jgf 3 569 965 = true := by decide +kernel
theorem part_jggj : scan (.fork initial deck) 14 f_jggj 4 9669 9669 = true := by decide +kernel
theorem part_jgg : scan (.fork initial deck) 15 f_jgg 3 669 966 = true := by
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
    · exact part_jggj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jgh : scan (.fork initial deck) 15 f_jgh 3 769 967 = true := by decide +kernel
theorem part_jgje : scan (.fork initial deck) 14 f_jgje 4 4969 9694 = true := by decide +kernel
theorem part_jgjf : scan (.fork initial deck) 14 f_jgjf 4 5969 9695 = true := by decide +kernel
theorem part_jgjh : scan (.fork initial deck) 14 f_jgjh 4 7969 9697 = true := by decide +kernel
theorem part_jgji : scan (.fork initial deck) 14 f_jgji 4 8969 9698 = true := by decide +kernel
theorem part_jgjj : scan (.fork initial deck) 14 f_jgjj 4 9969 9699 = true := by decide +kernel
theorem part_jgjn : scan (.fork initial deck) 14 f_jgjn 4 13969 9703 = true := by decide +kernel
theorem part_jgj : scan (.fork initial deck) 15 f_jgj 3 969 969 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgje
  · apply takeCell
    · decide +kernel
    · exact part_jgjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgjh
  · apply takeCell
    · decide +kernel
    · exact part_jgji
  · apply takeCell
    · decide +kernel
    · exact part_jgjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jgk : scan (.fork initial deck) 15 f_jgk 3 1069 970 = true := by decide +kernel
theorem part_jgl : scan (.fork initial deck) 15 f_jgl 3 1169 971 = true := by decide +kernel
theorem part_jgma : scan (.fork initial deck) 14 f_jgma 4 1269 9720 = true := by decide +kernel
theorem part_jgmb : scan (.fork initial deck) 14 f_jgmb 4 2269 9721 = true := by decide +kernel
theorem part_jgmc : scan (.fork initial deck) 14 f_jgmc 4 3269 9722 = true := by decide +kernel
theorem part_jgmf : scan (.fork initial deck) 14 f_jgmf 4 6269 9725 = true := by decide +kernel
theorem part_jgmh : scan (.fork initial deck) 14 f_jgmh 4 8269 9727 = true := by decide +kernel
theorem part_jgmi : scan (.fork initial deck) 14 f_jgmi 4 9269 9728 = true := by decide +kernel
theorem part_jgmj : scan (.fork initial deck) 14 f_jgmj 4 10269 9729 = true := by decide +kernel
theorem part_jgml : scan (.fork initial deck) 14 f_jgml 4 12269 9731 = true := by decide +kernel
theorem part_jgmq : scan (.fork initial deck) 14 f_jgmq 4 17269 9736 = true := by decide +kernel
theorem part_jgmr : scan (.fork initial deck) 14 f_jgmr 4 18269 9737 = true := by decide +kernel
theorem part_jgm : scan (.fork initial deck) 15 f_jgm 3 1269 972 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jgma
  · apply takeCell
    · decide +kernel
    · exact part_jgmb
  · apply takeCell
    · decide +kernel
    · exact part_jgmc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgmf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgmh
  · apply takeCell
    · decide +kernel
    · exact part_jgmi
  · apply takeCell
    · decide +kernel
    · exact part_jgmj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgml
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgmq
  · apply takeCell
    · decide +kernel
    · exact part_jgmr
  · decide +kernel

theorem part_jgn : scan (.fork initial deck) 15 f_jgn 3 1369 973 = true := by decide +kernel
theorem part_jgo : scan (.fork initial deck) 15 f_jgo 3 1469 974 = true := by decide +kernel
theorem part_jgp : scan (.fork initial deck) 15 f_jgp 3 1569 975 = true := by decide +kernel
theorem part_jgr : scan (.fork initial deck) 15 f_jgr 3 1769 977 = true := by decide +kernel
theorem part_jgs : scan (.fork initial deck) 15 f_jgs 3 1869 978 = true := by decide +kernel
theorem part_jg : scan (.fork initial deck) 16 f_jg 2 69 96 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgb
  · apply takeCell
    · decide +kernel
    · exact part_jgc
  · apply takeCell
    · decide +kernel
    · exact part_jgd
  · apply takeCell
    · decide +kernel
    · exact part_jge
  · apply takeCell
    · decide +kernel
    · exact part_jgf
  · apply takeCell
    · decide +kernel
    · exact part_jgg
  · apply takeCell
    · decide +kernel
    · exact part_jgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgj
  · apply takeCell
    · decide +kernel
    · exact part_jgk
  · apply takeCell
    · decide +kernel
    · exact part_jgl
  · apply takeCell
    · decide +kernel
    · exact part_jgm
  · apply takeCell
    · decide +kernel
    · exact part_jgn
  · apply takeCell
    · decide +kernel
    · exact part_jgo
  · apply takeCell
    · decide +kernel
    · exact part_jgp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jgr
  · apply takeCell
    · decide +kernel
    · exact part_jgs

theorem part_jhaa : scan (.fork initial deck) 14 f_jhaa 4 79 9700 = true := by decide +kernel
theorem part_jhab : scan (.fork initial deck) 14 f_jhab 4 1079 9701 = true := by decide +kernel
theorem part_jhac : scan (.fork initial deck) 14 f_jhac 4 2079 9702 = true := by decide +kernel
theorem part_jhai : scan (.fork initial deck) 14 f_jhai 4 8079 9708 = true := by decide +kernel
theorem part_jhaj : scan (.fork initial deck) 14 f_jhaj 4 9079 9709 = true := by decide +kernel
theorem part_jhak : scan (.fork initial deck) 14 f_jhak 4 10079 9710 = true := by decide +kernel
theorem part_jhal : scan (.fork initial deck) 14 f_jhal 4 11079 9711 = true := by decide +kernel
theorem part_jham : scan (.fork initial deck) 14 f_jham 4 12079 9712 = true := by decide +kernel
theorem part_jhar : scan (.fork initial deck) 14 f_jhar 4 17079 9717 = true := by decide +kernel
theorem part_jhas : scan (.fork initial deck) 14 f_jhas 4 18079 9718 = true := by decide +kernel
theorem part_jha : scan (.fork initial deck) 15 f_jha 3 79 970 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jhaa
  · apply takeCell
    · decide +kernel
    · exact part_jhab
  · apply takeCell
    · decide +kernel
    · exact part_jhac
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhai
  · apply takeCell
    · decide +kernel
    · exact part_jhaj
  · apply takeCell
    · decide +kernel
    · exact part_jhak
  · apply takeCell
    · decide +kernel
    · exact part_jhal
  · apply takeCell
    · decide +kernel
    · exact part_jham
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhar
  · apply takeCell
    · decide +kernel
    · exact part_jhas

theorem part_jhb : scan (.fork initial deck) 15 f_jhb 3 179 971 = true := by decide +kernel
theorem part_jhc : scan (.fork initial deck) 15 f_jhc 3 279 972 = true := by decide +kernel
theorem part_jhd : scan (.fork initial deck) 15 f_jhd 3 379 973 = true := by decide +kernel
theorem part_jhf : scan (.fork initial deck) 15 f_jhf 3 579 975 = true := by decide +kernel
theorem part_jhg : scan (.fork initial deck) 15 f_jhg 3 679 976 = true := by decide +kernel
theorem part_jhh : scan (.fork initial deck) 15 f_jhh 3 779 977 = true := by decide +kernel
theorem part_jhia : scan (.fork initial deck) 14 f_jhia 4 879 9780 = true := by decide +kernel
theorem part_jhib : scan (.fork initial deck) 14 f_jhib 4 1879 9781 = true := by decide +kernel
theorem part_jhic : scan (.fork initial deck) 14 f_jhic 4 2879 9782 = true := by decide +kernel
theorem part_jhih : scan (.fork initial deck) 14 f_jhih 4 7879 9787 = true := by decide +kernel
theorem part_jhii : scan (.fork initial deck) 14 f_jhii 4 8879 9788 = true := by decide +kernel
theorem part_jhij : scan (.fork initial deck) 14 f_jhij 4 9879 9789 = true := by decide +kernel
theorem part_jhik : scan (.fork initial deck) 14 f_jhik 4 10879 9790 = true := by decide +kernel
theorem part_jhiq : scan (.fork initial deck) 14 f_jhiq 4 16879 9796 = true := by decide +kernel
theorem part_jhir : scan (.fork initial deck) 14 f_jhir 4 17879 9797 = true := by decide +kernel
theorem part_jhi : scan (.fork initial deck) 15 f_jhi 3 879 978 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jhia
  · apply takeCell
    · decide +kernel
    · exact part_jhib
  · apply takeCell
    · decide +kernel
    · exact part_jhic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhih
  · apply takeCell
    · decide +kernel
    · exact part_jhii
  · apply takeCell
    · decide +kernel
    · exact part_jhij
  · apply takeCell
    · decide +kernel
    · exact part_jhik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhiq
  · apply takeCell
    · decide +kernel
    · exact part_jhir
  · decide +kernel

theorem part_jhj : scan (.fork initial deck) 15 f_jhj 3 979 979 = true := by decide +kernel
theorem part_jhkb : scan (.fork initial deck) 14 f_jhkb 4 2079 9801 = true := by decide +kernel
theorem part_jhkc : scan (.fork initial deck) 14 f_jhkc 4 3079 9802 = true := by decide +kernel
theorem part_jhkd : scan (.fork initial deck) 14 f_jhkd 4 4079 9803 = true := by decide +kernel
theorem part_jhkl : scan (.fork initial deck) 14 f_jhkl 4 12079 9811 = true := by decide +kernel
theorem part_jhkm : scan (.fork initial deck) 14 f_jhkm 4 13079 9812 = true := by decide +kernel
theorem part_jhk : scan (.fork initial deck) 15 f_jhk 3 1079 980 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhkb
  · apply takeCell
    · decide +kernel
    · exact part_jhkc
  · apply takeCell
    · decide +kernel
    · exact part_jhkd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhkl
  · apply takeCell
    · decide +kernel
    · exact part_jhkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jhl : scan (.fork initial deck) 15 f_jhl 3 1179 981 = true := by decide +kernel
theorem part_jhp : scan (.fork initial deck) 15 f_jhp 3 1579 985 = true := by decide +kernel
theorem part_jhq : scan (.fork initial deck) 15 f_jhq 3 1679 986 = true := by decide +kernel
theorem part_jh : scan (.fork initial deck) 16 f_jh 2 79 97 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jha
  · apply takeCell
    · decide +kernel
    · exact part_jhb
  · apply takeCell
    · decide +kernel
    · exact part_jhc
  · apply takeCell
    · decide +kernel
    · exact part_jhd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhf
  · apply takeCell
    · decide +kernel
    · exact part_jhg
  · apply takeCell
    · decide +kernel
    · exact part_jhh
  · apply takeCell
    · decide +kernel
    · exact part_jhi
  · apply takeCell
    · decide +kernel
    · exact part_jhj
  · apply takeCell
    · decide +kernel
    · exact part_jhk
  · apply takeCell
    · decide +kernel
    · exact part_jhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jhp
  · apply takeCell
    · decide +kernel
    · exact part_jhq
  · decide +kernel
  · decide +kernel

theorem part_jic : scan (.fork initial deck) 15 f_jic 3 289 982 = true := by decide +kernel
theorem part_jie : scan (.fork initial deck) 15 f_jie 3 489 984 = true := by decide +kernel
theorem part_jif : scan (.fork initial deck) 15 f_jif 3 589 985 = true := by decide +kernel
theorem part_jig : scan (.fork initial deck) 15 f_jig 3 689 986 = true := by decide +kernel
theorem part_jiha : scan (.fork initial deck) 14 f_jiha 4 789 9870 = true := by decide +kernel
theorem part_jihb : scan (.fork initial deck) 14 f_jihb 4 1789 9871 = true := by decide +kernel
theorem part_jihc : scan (.fork initial deck) 14 f_jihc 4 2789 9872 = true := by decide +kernel
theorem part_jihr : scan (.fork initial deck) 14 f_jihr 4 17789 9887 = true := by decide +kernel
theorem part_jih : scan (.fork initial deck) 15 f_jih 3 789 987 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jiha
  · apply takeCell
    · decide +kernel
    · exact part_jihb
  · apply takeCell
    · decide +kernel
    · exact part_jihc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_jihr
  · decide +kernel

theorem part_jii : scan (.fork initial deck) 15 f_jii 3 889 988 = true := by decide +kernel
theorem part_jij : scan (.fork initial deck) 15 f_jij 3 989 989 = true := by decide +kernel
theorem part_jin : scan (.fork initial deck) 15 f_jin 3 1389 993 = true := by decide +kernel
theorem part_jio : scan (.fork initial deck) 15 f_jio 3 1489 994 = true := by decide +kernel
theorem part_jiq : scan (.fork initial deck) 15 f_jiq 3 1689 996 = true := by decide +kernel
theorem part_jir : scan (.fork initial deck) 15 f_jir 3 1789 997 = true := by decide +kernel
theorem part_jis : scan (.fork initial deck) 15 f_jis 3 1889 998 = true := by decide +kernel
theorem part_ji : scan (.fork initial deck) 16 f_ji 2 89 98 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jie
  · apply takeCell
    · decide +kernel
    · exact part_jif
  · apply takeCell
    · decide +kernel
    · exact part_jig
  · apply takeCell
    · decide +kernel
    · exact part_jih
  · apply takeCell
    · decide +kernel
    · exact part_jii
  · apply takeCell
    · decide +kernel
    · exact part_jij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jin
  · apply takeCell
    · decide +kernel
    · exact part_jio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jiq
  · apply takeCell
    · decide +kernel
    · exact part_jir
  · apply takeCell
    · decide +kernel
    · exact part_jis

theorem part_jjaa : scan (.fork initial deck) 14 f_jjaa 4 99 9900 = true := by decide +kernel
theorem part_jjad : scan (.fork initial deck) 14 f_jjad 4 3099 9903 = true := by decide +kernel
theorem part_jjae : scan (.fork initial deck) 14 f_jjae 4 4099 9904 = true := by decide +kernel
theorem part_jjah : scan (.fork initial deck) 14 f_jjah 4 7099 9907 = true := by decide +kernel
theorem part_jjaj : scan (.fork initial deck) 14 f_jjaj 4 9099 9909 = true := by decide +kernel
theorem part_jja : scan (.fork initial deck) 15 f_jja 3 99 990 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jjaa
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjad
  · apply takeCell
    · decide +kernel
    · exact part_jjae
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjah
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjaj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jjba : scan (.fork initial deck) 14 f_jjba 4 199 9910 = true := by decide +kernel
theorem part_jjbb : scan (.fork initial deck) 14 f_jjbb 4 1199 9911 = true := by decide +kernel
theorem part_jjbc : scan (.fork initial deck) 14 f_jjbc 4 2199 9912 = true := by decide +kernel
theorem part_jjbd : scan (.fork initial deck) 14 f_jjbd 4 3199 9913 = true := by decide +kernel
theorem part_jjbe : scan (.fork initial deck) 14 f_jjbe 4 4199 9914 = true := by decide +kernel
theorem part_jjbi : scan (.fork initial deck) 14 f_jjbi 4 8199 9918 = true := by decide +kernel
theorem part_jjbk : scan (.fork initial deck) 14 f_jjbk 4 10199 9920 = true := by decide +kernel
theorem part_jjb : scan (.fork initial deck) 15 f_jjb 3 199 991 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jjba
  · apply takeCell
    · decide +kernel
    · exact part_jjbb
  · apply takeCell
    · decide +kernel
    · exact part_jjbc
  · apply takeCell
    · decide +kernel
    · exact part_jjbd
  · apply takeCell
    · decide +kernel
    · exact part_jjbe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjbi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jjc : scan (.fork initial deck) 15 f_jjc 3 299 992 = true := by decide +kernel
theorem part_jjda : scan (.fork initial deck) 14 f_jjda 4 399 9930 = true := by decide +kernel
theorem part_jjdc : scan (.fork initial deck) 14 f_jjdc 4 2399 9932 = true := by decide +kernel
theorem part_jjdd : scan (.fork initial deck) 14 f_jjdd 4 3399 9933 = true := by decide +kernel
theorem part_jjde : scan (.fork initial deck) 14 f_jjde 4 4399 9934 = true := by decide +kernel
theorem part_jjdf : scan (.fork initial deck) 14 f_jjdf 4 5399 9935 = true := by decide +kernel
theorem part_jjdg : scan (.fork initial deck) 14 f_jjdg 4 6399 9936 = true := by decide +kernel
theorem part_jjdh : scan (.fork initial deck) 14 f_jjdh 4 7399 9937 = true := by decide +kernel
theorem part_jjdi : scan (.fork initial deck) 14 f_jjdi 4 8399 9938 = true := by decide +kernel
theorem part_jjdj : scan (.fork initial deck) 14 f_jjdj 4 9399 9939 = true := by decide +kernel
theorem part_jjdl : scan (.fork initial deck) 14 f_jjdl 4 11399 9941 = true := by decide +kernel
theorem part_jjd : scan (.fork initial deck) 15 f_jjd 3 399 993 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jjda
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjdc
  · apply takeCell
    · decide +kernel
    · exact part_jjdd
  · apply takeCell
    · decide +kernel
    · exact part_jjde
  · apply takeCell
    · decide +kernel
    · exact part_jjdf
  · apply takeCell
    · decide +kernel
    · exact part_jjdg
  · apply takeCell
    · decide +kernel
    · exact part_jjdh
  · apply takeCell
    · decide +kernel
    · exact part_jjdi
  · apply takeCell
    · decide +kernel
    · exact part_jjdj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjdl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jje : scan (.fork initial deck) 15 f_jje 3 499 994 = true := by decide +kernel
theorem part_jjfa : scan (.fork initial deck) 14 f_jjfa 4 599 9950 = true := by decide +kernel
theorem part_jjfb : scan (.fork initial deck) 14 f_jjfb 4 1599 9951 = true := by decide +kernel
theorem part_jjfc : scan (.fork initial deck) 14 f_jjfc 4 2599 9952 = true := by decide +kernel
theorem part_jjfe : scan (.fork initial deck) 14 f_jjfe 4 4599 9954 = true := by decide +kernel
theorem part_jjff : scan (.fork initial deck) 14 f_jjff 4 5599 9955 = true := by decide +kernel
theorem part_jjfg : scan (.fork initial deck) 14 f_jjfg 4 6599 9956 = true := by decide +kernel
theorem part_jjfh : scan (.fork initial deck) 14 f_jjfh 4 7599 9957 = true := by decide +kernel
theorem part_jjfi : scan (.fork initial deck) 14 f_jjfi 4 8599 9958 = true := by decide +kernel
theorem part_jjfj : scan (.fork initial deck) 14 f_jjfj 4 9599 9959 = true := by decide +kernel
theorem part_jjfk : scan (.fork initial deck) 14 f_jjfk 4 10599 9960 = true := by decide +kernel
theorem part_jjfn : scan (.fork initial deck) 14 f_jjfn 4 13599 9963 = true := by decide +kernel
theorem part_jjfo : scan (.fork initial deck) 14 f_jjfo 4 14599 9964 = true := by decide +kernel
theorem part_jjf : scan (.fork initial deck) 15 f_jjf 3 599 995 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jjfa
  · apply takeCell
    · decide +kernel
    · exact part_jjfb
  · apply takeCell
    · decide +kernel
    · exact part_jjfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjfe
  · apply takeCell
    · decide +kernel
    · exact part_jjff
  · apply takeCell
    · decide +kernel
    · exact part_jjfg
  · apply takeCell
    · decide +kernel
    · exact part_jjfh
  · apply takeCell
    · decide +kernel
    · exact part_jjfi
  · apply takeCell
    · decide +kernel
    · exact part_jjfj
  · apply takeCell
    · decide +kernel
    · exact part_jjfk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjfn
  · apply takeCell
    · decide +kernel
    · exact part_jjfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jjgc : scan (.fork initial deck) 14 f_jjgc 4 2699 9962 = true := by decide +kernel
theorem part_jjgd : scan (.fork initial deck) 14 f_jjgd 4 3699 9963 = true := by decide +kernel
theorem part_jjgg : scan (.fork initial deck) 14 f_jjgg 4 6699 9966 = true := by decide +kernel
theorem part_jjgh : scan (.fork initial deck) 14 f_jjgh 4 7699 9967 = true := by decide +kernel
theorem part_jjgj : scan (.fork initial deck) 14 f_jjgj 4 9699 9969 = true := by decide +kernel
theorem part_jjg : scan (.fork initial deck) 15 f_jjg 3 699 996 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjgc
  · apply takeCell
    · decide +kernel
    · exact part_jjgd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjgg
  · apply takeCell
    · decide +kernel
    · exact part_jjgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjgj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jjhc : scan (.fork initial deck) 14 f_jjhc 4 2799 9972 = true := by decide +kernel
theorem part_jjhh : scan (.fork initial deck) 14 f_jjhh 4 7799 9977 = true := by decide +kernel
theorem part_jjhi : scan (.fork initial deck) 14 f_jjhi 4 8799 9978 = true := by decide +kernel
theorem part_jjhj : scan (.fork initial deck) 14 f_jjhj 4 9799 9979 = true := by decide +kernel
theorem part_jjhk : scan (.fork initial deck) 14 f_jjhk 4 10799 9980 = true := by decide +kernel
theorem part_jjhq : scan (.fork initial deck) 14 f_jjhq 4 16799 9986 = true := by decide +kernel
theorem part_jjh : scan (.fork initial deck) 15 f_jjh 3 799 997 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjhc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjhh
  · apply takeCell
    · decide +kernel
    · exact part_jjhi
  · apply takeCell
    · decide +kernel
    · exact part_jjhj
  · apply takeCell
    · decide +kernel
    · exact part_jjhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjhq
  · decide +kernel
  · decide +kernel

theorem part_jji : scan (.fork initial deck) 15 f_jji 3 899 998 = true := by decide +kernel
theorem part_jjja : scan (.fork initial deck) 14 f_jjja 4 999 9990 = true := by decide +kernel
theorem part_jjjb : scan (.fork initial deck) 14 f_jjjb 4 1999 9991 = true := by decide +kernel
theorem part_jjji : scan (.fork initial deck) 14 f_jjji 4 8999 9998 = true := by decide +kernel
theorem part_jjjj : scan (.fork initial deck) 14 f_jjjj 4 9999 9999 = true := by decide +kernel
theorem part_jjjk : scan (.fork initial deck) 14 f_jjjk 4 10999 10000 = true := by decide +kernel
theorem part_jjjm : scan (.fork initial deck) 14 f_jjjm 4 12999 10002 = true := by decide +kernel
theorem part_jjjo : scan (.fork initial deck) 14 f_jjjo 4 14999 10004 = true := by decide +kernel
theorem part_jjjp : scan (.fork initial deck) 14 f_jjjp 4 15999 10005 = true := by decide +kernel
theorem part_jjjq : scan (.fork initial deck) 14 f_jjjq 4 16999 10006 = true := by decide +kernel
theorem part_jjjr : scan (.fork initial deck) 14 f_jjjr 4 17999 10007 = true := by decide +kernel
theorem part_jjjs : scan (.fork initial deck) 14 f_jjjs 4 18999 10008 = true := by decide +kernel
theorem part_jjj : scan (.fork initial deck) 15 f_jjj 3 999 999 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jjja
  · apply takeCell
    · decide +kernel
    · exact part_jjjb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjji
  · apply takeCell
    · decide +kernel
    · exact part_jjjj
  · apply takeCell
    · decide +kernel
    · exact part_jjjk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjjm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjjo
  · apply takeCell
    · decide +kernel
    · exact part_jjjp
  · apply takeCell
    · decide +kernel
    · exact part_jjjq
  · apply takeCell
    · decide +kernel
    · exact part_jjjr
  · apply takeCell
    · decide +kernel
    · exact part_jjjs

theorem part_jjkb : scan (.fork initial deck) 14 f_jjkb 4 2099 10001 = true := by decide +kernel
theorem part_jjki : scan (.fork initial deck) 14 f_jjki 4 9099 10008 = true := by decide +kernel
theorem part_jjkj : scan (.fork initial deck) 14 f_jjkj 4 10099 10009 = true := by decide +kernel
theorem part_jjkm : scan (.fork initial deck) 14 f_jjkm 4 13099 10012 = true := by decide +kernel
theorem part_jjkp : scan (.fork initial deck) 14 f_jjkp 4 16099 10015 = true := by decide +kernel
theorem part_jjkr : scan (.fork initial deck) 14 f_jjkr 4 18099 10017 = true := by decide +kernel
theorem part_jjks : scan (.fork initial deck) 14 f_jjks 4 19099 10018 = true := by decide +kernel
theorem part_jjk : scan (.fork initial deck) 15 f_jjk 3 1099 1000 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjkb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjki
  · apply takeCell
    · decide +kernel
    · exact part_jjkj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjkm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjkp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjkr
  · apply takeCell
    · decide +kernel
    · exact part_jjks

theorem part_jjl : scan (.fork initial deck) 15 f_jjl 3 1199 1001 = true := by decide +kernel
theorem part_jjm : scan (.fork initial deck) 15 f_jjm 3 1299 1002 = true := by decide +kernel
theorem part_jjn : scan (.fork initial deck) 15 f_jjn 3 1399 1003 = true := by decide +kernel
theorem part_jjoc : scan (.fork initial deck) 14 f_jjoc 4 3499 10042 = true := by decide +kernel
theorem part_jjod : scan (.fork initial deck) 14 f_jjod 4 4499 10043 = true := by decide +kernel
theorem part_jjof : scan (.fork initial deck) 14 f_jjof 4 6499 10045 = true := by decide +kernel
theorem part_jjoj : scan (.fork initial deck) 14 f_jjoj 4 10499 10049 = true := by decide +kernel
theorem part_jjoo : scan (.fork initial deck) 14 f_jjoo 4 15499 10054 = true := by decide +kernel
theorem part_jjos : scan (.fork initial deck) 14 f_jjos 4 19499 10058 = true := by decide +kernel
theorem part_jjo : scan (.fork initial deck) 15 f_jjo 3 1499 1004 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjoc
  · apply takeCell
    · decide +kernel
    · exact part_jjod
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjof
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjoj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjos

theorem part_jjph : scan (.fork initial deck) 14 f_jjph 4 8599 10057 = true := by decide +kernel
theorem part_jjpj : scan (.fork initial deck) 14 f_jjpj 4 10599 10059 = true := by decide +kernel
theorem part_jjpq : scan (.fork initial deck) 14 f_jjpq 4 17599 10066 = true := by decide +kernel
theorem part_jjpr : scan (.fork initial deck) 14 f_jjpr 4 18599 10067 = true := by decide +kernel
theorem part_jjps : scan (.fork initial deck) 14 f_jjps 4 19599 10068 = true := by decide +kernel
theorem part_jjp : scan (.fork initial deck) 15 f_jjp 3 1599 1005 = true := by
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
    · exact part_jjph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjpq
  · apply takeCell
    · decide +kernel
    · exact part_jjpr
  · apply takeCell
    · decide +kernel
    · exact part_jjps

theorem part_jjr : scan (.fork initial deck) 15 f_jjr 3 1799 1007 = true := by decide +kernel
theorem part_jjs : scan (.fork initial deck) 15 f_jjs 3 1899 1008 = true := by decide +kernel
theorem part_jj : scan (.fork initial deck) 16 f_jj 2 99 99 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jja
  · apply takeCell
    · decide +kernel
    · exact part_jjb
  · apply takeCell
    · decide +kernel
    · exact part_jjc
  · apply takeCell
    · decide +kernel
    · exact part_jjd
  · apply takeCell
    · decide +kernel
    · exact part_jje
  · apply takeCell
    · decide +kernel
    · exact part_jjf
  · apply takeCell
    · decide +kernel
    · exact part_jjg
  · apply takeCell
    · decide +kernel
    · exact part_jjh
  · apply takeCell
    · decide +kernel
    · exact part_jji
  · apply takeCell
    · decide +kernel
    · exact part_jjj
  · apply takeCell
    · decide +kernel
    · exact part_jjk
  · apply takeCell
    · decide +kernel
    · exact part_jjl
  · apply takeCell
    · decide +kernel
    · exact part_jjm
  · apply takeCell
    · decide +kernel
    · exact part_jjn
  · apply takeCell
    · decide +kernel
    · exact part_jjo
  · apply takeCell
    · decide +kernel
    · exact part_jjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jjr
  · apply takeCell
    · decide +kernel
    · exact part_jjs

theorem part_jkba : scan (.fork initial deck) 14 f_jkba 4 209 10010 = true := by decide +kernel
theorem part_jkbb : scan (.fork initial deck) 14 f_jkbb 4 1209 10011 = true := by decide +kernel
theorem part_jkbd : scan (.fork initial deck) 14 f_jkbd 4 3209 10013 = true := by decide +kernel
theorem part_jkbe : scan (.fork initial deck) 14 f_jkbe 4 4209 10014 = true := by decide +kernel
theorem part_jkbh : scan (.fork initial deck) 14 f_jkbh 4 7209 10017 = true := by decide +kernel
theorem part_jkbj : scan (.fork initial deck) 14 f_jkbj 4 9209 10019 = true := by decide +kernel
theorem part_jkb : scan (.fork initial deck) 15 f_jkb 3 209 1001 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jkba
  · apply takeCell
    · decide +kernel
    · exact part_jkbb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkbd
  · apply takeCell
    · decide +kernel
    · exact part_jkbe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkbj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jkcc : scan (.fork initial deck) 14 f_jkcc 4 2309 10022 = true := by decide +kernel
theorem part_jkcd : scan (.fork initial deck) 14 f_jkcd 4 3309 10023 = true := by decide +kernel
theorem part_jkce : scan (.fork initial deck) 14 f_jkce 4 4309 10024 = true := by decide +kernel
theorem part_jkcf : scan (.fork initial deck) 14 f_jkcf 4 5309 10025 = true := by decide +kernel
theorem part_jkci : scan (.fork initial deck) 14 f_jkci 4 8309 10028 = true := by decide +kernel
theorem part_jkck : scan (.fork initial deck) 14 f_jkck 4 10309 10030 = true := by decide +kernel
theorem part_jkc : scan (.fork initial deck) 15 f_jkc 3 309 1002 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkcc
  · apply takeCell
    · decide +kernel
    · exact part_jkcd
  · apply takeCell
    · decide +kernel
    · exact part_jkce
  · apply takeCell
    · decide +kernel
    · exact part_jkcf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkci
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jkd : scan (.fork initial deck) 15 f_jkd 3 409 1003 = true := by decide +kernel
theorem part_jkef : scan (.fork initial deck) 14 f_jkef 4 5509 10045 = true := by decide +kernel
theorem part_jkeg : scan (.fork initial deck) 14 f_jkeg 4 6509 10046 = true := by decide +kernel
theorem part_jkeh : scan (.fork initial deck) 14 f_jkeh 4 7509 10047 = true := by decide +kernel
theorem part_jkei : scan (.fork initial deck) 14 f_jkei 4 8509 10048 = true := by decide +kernel
theorem part_jkej : scan (.fork initial deck) 14 f_jkej 4 9509 10049 = true := by decide +kernel
theorem part_jkel : scan (.fork initial deck) 14 f_jkel 4 11509 10051 = true := by decide +kernel
theorem part_jke : scan (.fork initial deck) 15 f_jke 3 509 1004 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkef
  · apply takeCell
    · decide +kernel
    · exact part_jkeg
  · apply takeCell
    · decide +kernel
    · exact part_jkeh
  · apply takeCell
    · decide +kernel
    · exact part_jkei
  · apply takeCell
    · decide +kernel
    · exact part_jkej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jkf : scan (.fork initial deck) 15 f_jkf 3 609 1005 = true := by decide +kernel
theorem part_jkg : scan (.fork initial deck) 15 f_jkg 3 709 1006 = true := by decide +kernel
theorem part_jkh : scan (.fork initial deck) 15 f_jkh 3 809 1007 = true := by decide +kernel
theorem part_jki : scan (.fork initial deck) 15 f_jki 3 909 1008 = true := by decide +kernel
theorem part_jkjd : scan (.fork initial deck) 14 f_jkjd 4 4009 10093 = true := by decide +kernel
theorem part_jkje : scan (.fork initial deck) 14 f_jkje 4 5009 10094 = true := by decide +kernel
theorem part_jkji : scan (.fork initial deck) 14 f_jkji 4 9009 10098 = true := by decide +kernel
theorem part_jkjj : scan (.fork initial deck) 14 f_jkjj 4 10009 10099 = true := by decide +kernel
theorem part_jkjk : scan (.fork initial deck) 14 f_jkjk 4 11009 10100 = true := by decide +kernel
theorem part_jkjl : scan (.fork initial deck) 14 f_jkjl 4 12009 10101 = true := by decide +kernel
theorem part_jkjm : scan (.fork initial deck) 14 f_jkjm 4 13009 10102 = true := by decide +kernel
theorem part_jkjn : scan (.fork initial deck) 14 f_jkjn 4 14009 10103 = true := by decide +kernel
theorem part_jkjr : scan (.fork initial deck) 14 f_jkjr 4 18009 10107 = true := by decide +kernel
theorem part_jkjs : scan (.fork initial deck) 14 f_jkjs 4 19009 10108 = true := by decide +kernel
theorem part_jkj : scan (.fork initial deck) 15 f_jkj 3 1009 1009 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkjd
  · apply takeCell
    · decide +kernel
    · exact part_jkje
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkji
  · apply takeCell
    · decide +kernel
    · exact part_jkjj
  · apply takeCell
    · decide +kernel
    · exact part_jkjk
  · apply takeCell
    · decide +kernel
    · exact part_jkjl
  · apply takeCell
    · decide +kernel
    · exact part_jkjm
  · apply takeCell
    · decide +kernel
    · exact part_jkjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkjr
  · apply takeCell
    · decide +kernel
    · exact part_jkjs

theorem part_jkkj : scan (.fork initial deck) 14 f_jkkj 4 10109 10109 = true := by decide +kernel
theorem part_jkkk : scan (.fork initial deck) 14 f_jkkk 4 11109 10110 = true := by decide +kernel
theorem part_jkkl : scan (.fork initial deck) 14 f_jkkl 4 12109 10111 = true := by decide +kernel
theorem part_jkkm : scan (.fork initial deck) 14 f_jkkm 4 13109 10112 = true := by decide +kernel
theorem part_jkkn : scan (.fork initial deck) 14 f_jkkn 4 14109 10113 = true := by decide +kernel
theorem part_jkko : scan (.fork initial deck) 14 f_jkko 4 15109 10114 = true := by decide +kernel
theorem part_jkkq : scan (.fork initial deck) 14 f_jkkq 4 17109 10116 = true := by decide +kernel
theorem part_jkkr : scan (.fork initial deck) 14 f_jkkr 4 18109 10117 = true := by decide +kernel
theorem part_jkks : scan (.fork initial deck) 14 f_jkks 4 19109 10118 = true := by decide +kernel
theorem part_jkk : scan (.fork initial deck) 15 f_jkk 3 1109 1010 = true := by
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
    · exact part_jkkj
  · apply takeCell
    · decide +kernel
    · exact part_jkkk
  · apply takeCell
    · decide +kernel
    · exact part_jkkl
  · apply takeCell
    · decide +kernel
    · exact part_jkkm
  · apply takeCell
    · decide +kernel
    · exact part_jkkn
  · apply takeCell
    · decide +kernel
    · exact part_jkko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkkq
  · apply takeCell
    · decide +kernel
    · exact part_jkkr
  · apply takeCell
    · decide +kernel
    · exact part_jkks

theorem part_jkl : scan (.fork initial deck) 15 f_jkl 3 1209 1011 = true := by decide +kernel
theorem part_jkm : scan (.fork initial deck) 15 f_jkm 3 1309 1012 = true := by decide +kernel
theorem part_jko : scan (.fork initial deck) 15 f_jko 3 1509 1014 = true := by decide +kernel
theorem part_jk : scan (.fork initial deck) 16 f_jk 2 109 100 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jkb
  · apply takeCell
    · decide +kernel
    · exact part_jkc
  · apply takeCell
    · decide +kernel
    · exact part_jkd
  · apply takeCell
    · decide +kernel
    · exact part_jke
  · apply takeCell
    · decide +kernel
    · exact part_jkf
  · apply takeCell
    · decide +kernel
    · exact part_jkg
  · apply takeCell
    · decide +kernel
    · exact part_jkh
  · apply takeCell
    · decide +kernel
    · exact part_jki
  · apply takeCell
    · decide +kernel
    · exact part_jkj
  · apply takeCell
    · decide +kernel
    · exact part_jkk
  · apply takeCell
    · decide +kernel
    · exact part_jkl
  · apply takeCell
    · decide +kernel
    · exact part_jkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jlb : scan (.fork initial deck) 15 f_jlb 3 219 1011 = true := by decide +kernel
theorem part_jlc : scan (.fork initial deck) 15 f_jlc 3 319 1012 = true := by decide +kernel
theorem part_jld : scan (.fork initial deck) 15 f_jld 3 419 1013 = true := by decide +kernel
theorem part_jlec : scan (.fork initial deck) 14 f_jlec 4 2519 10142 = true := by decide +kernel
theorem part_jlee : scan (.fork initial deck) 14 f_jlee 4 4519 10144 = true := by decide +kernel
theorem part_jleg : scan (.fork initial deck) 14 f_jleg 4 6519 10146 = true := by decide +kernel
theorem part_jleh : scan (.fork initial deck) 14 f_jleh 4 7519 10147 = true := by decide +kernel
theorem part_jlei : scan (.fork initial deck) 14 f_jlei 4 8519 10148 = true := by decide +kernel
theorem part_jlel : scan (.fork initial deck) 14 f_jlel 4 11519 10151 = true := by decide +kernel
theorem part_jle : scan (.fork initial deck) 15 f_jle 3 519 1014 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jleg
  · apply takeCell
    · decide +kernel
    · exact part_jleh
  · apply takeCell
    · decide +kernel
    · exact part_jlei
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jlfd : scan (.fork initial deck) 14 f_jlfd 4 3619 10153 = true := by decide +kernel
theorem part_jlfe : scan (.fork initial deck) 14 f_jlfe 4 4619 10154 = true := by decide +kernel
theorem part_jlff : scan (.fork initial deck) 14 f_jlff 4 5619 10155 = true := by decide +kernel
theorem part_jlfg : scan (.fork initial deck) 14 f_jlfg 4 6619 10156 = true := by decide +kernel
theorem part_jlfj : scan (.fork initial deck) 14 f_jlfj 4 9619 10159 = true := by decide +kernel
theorem part_jlfk : scan (.fork initial deck) 14 f_jlfk 4 10619 10160 = true := by decide +kernel
theorem part_jlfl : scan (.fork initial deck) 14 f_jlfl 4 11619 10161 = true := by decide +kernel
theorem part_jlfm : scan (.fork initial deck) 14 f_jlfm 4 12619 10162 = true := by decide +kernel
theorem part_jlf : scan (.fork initial deck) 15 f_jlf 3 619 1015 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlfd
  · apply takeCell
    · decide +kernel
    · exact part_jlfe
  · apply takeCell
    · decide +kernel
    · exact part_jlff
  · apply takeCell
    · decide +kernel
    · exact part_jlfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlfj
  · apply takeCell
    · decide +kernel
    · exact part_jlfk
  · apply takeCell
    · decide +kernel
    · exact part_jlfl
  · apply takeCell
    · decide +kernel
    · exact part_jlfm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jlge : scan (.fork initial deck) 14 f_jlge 4 4719 10164 = true := by decide +kernel
theorem part_jlgf : scan (.fork initial deck) 14 f_jlgf 4 5719 10165 = true := by decide +kernel
theorem part_jlgg : scan (.fork initial deck) 14 f_jlgg 4 6719 10166 = true := by decide +kernel
theorem part_jlgh : scan (.fork initial deck) 14 f_jlgh 4 7719 10167 = true := by decide +kernel
theorem part_jlgj : scan (.fork initial deck) 14 f_jlgj 4 9719 10169 = true := by decide +kernel
theorem part_jlgl : scan (.fork initial deck) 14 f_jlgl 4 11719 10171 = true := by decide +kernel
theorem part_jlgm : scan (.fork initial deck) 14 f_jlgm 4 12719 10172 = true := by decide +kernel
theorem part_jlgn : scan (.fork initial deck) 14 f_jlgn 4 13719 10173 = true := by decide +kernel
theorem part_jlg : scan (.fork initial deck) 15 f_jlg 3 719 1016 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlge
  · apply takeCell
    · decide +kernel
    · exact part_jlgf
  · apply takeCell
    · decide +kernel
    · exact part_jlgg
  · apply takeCell
    · decide +kernel
    · exact part_jlgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlgj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlgl
  · apply takeCell
    · decide +kernel
    · exact part_jlgm
  · apply takeCell
    · decide +kernel
    · exact part_jlgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jlh : scan (.fork initial deck) 15 f_jlh 3 819 1017 = true := by decide +kernel
theorem part_jli : scan (.fork initial deck) 15 f_jli 3 919 1018 = true := by decide +kernel
theorem part_jlj : scan (.fork initial deck) 15 f_jlj 3 1019 1019 = true := by decide +kernel
theorem part_jlkj : scan (.fork initial deck) 14 f_jlkj 4 10119 10209 = true := by decide +kernel
theorem part_jlko : scan (.fork initial deck) 14 f_jlko 4 15119 10214 = true := by decide +kernel
theorem part_jlkp : scan (.fork initial deck) 14 f_jlkp 4 16119 10215 = true := by decide +kernel
theorem part_jlkr : scan (.fork initial deck) 14 f_jlkr 4 18119 10217 = true := by decide +kernel
theorem part_jlks : scan (.fork initial deck) 14 f_jlks 4 19119 10218 = true := by decide +kernel
theorem part_jlk : scan (.fork initial deck) 15 f_jlk 3 1119 1020 = true := by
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
    · exact part_jlkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlko
  · apply takeCell
    · decide +kernel
    · exact part_jlkp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlkr
  · apply takeCell
    · decide +kernel
    · exact part_jlks

theorem part_jll : scan (.fork initial deck) 15 f_jll 3 1219 1021 = true := by decide +kernel
theorem part_jl : scan (.fork initial deck) 16 f_jl 2 119 101 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jlb
  · apply takeCell
    · decide +kernel
    · exact part_jlc
  · apply takeCell
    · decide +kernel
    · exact part_jld
  · apply takeCell
    · decide +kernel
    · exact part_jle
  · apply takeCell
    · decide +kernel
    · exact part_jlf
  · apply takeCell
    · decide +kernel
    · exact part_jlg
  · apply takeCell
    · decide +kernel
    · exact part_jlh
  · apply takeCell
    · decide +kernel
    · exact part_jli
  · apply takeCell
    · decide +kernel
    · exact part_jlj
  · apply takeCell
    · decide +kernel
    · exact part_jlk
  · apply takeCell
    · decide +kernel
    · exact part_jll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jmb : scan (.fork initial deck) 15 f_jmb 3 229 1021 = true := by decide +kernel
theorem part_jmc : scan (.fork initial deck) 15 f_jmc 3 329 1022 = true := by decide +kernel
theorem part_jmda : scan (.fork initial deck) 14 f_jmda 4 429 10230 = true := by decide +kernel
theorem part_jmdd : scan (.fork initial deck) 14 f_jmdd 4 3429 10233 = true := by decide +kernel
theorem part_jmde : scan (.fork initial deck) 14 f_jmde 4 4429 10234 = true := by decide +kernel
theorem part_jmdf : scan (.fork initial deck) 14 f_jmdf 4 5429 10235 = true := by decide +kernel
theorem part_jmdh : scan (.fork initial deck) 14 f_jmdh 4 7429 10237 = true := by decide +kernel
theorem part_jmd : scan (.fork initial deck) 15 f_jmd 3 429 1023 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jmda
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmdd
  · apply takeCell
    · decide +kernel
    · exact part_jmde
  · apply takeCell
    · decide +kernel
    · exact part_jmdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmdh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jme : scan (.fork initial deck) 15 f_jme 3 529 1024 = true := by decide +kernel
theorem part_jmf : scan (.fork initial deck) 15 f_jmf 3 629 1025 = true := by decide +kernel
theorem part_jmg : scan (.fork initial deck) 15 f_jmg 3 729 1026 = true := by decide +kernel
theorem part_jmhh : scan (.fork initial deck) 14 f_jmhh 4 7829 10277 = true := by decide +kernel
theorem part_jmhj : scan (.fork initial deck) 14 f_jmhj 4 9829 10279 = true := by decide +kernel
theorem part_jmhl : scan (.fork initial deck) 14 f_jmhl 4 11829 10281 = true := by decide +kernel
theorem part_jmhn : scan (.fork initial deck) 14 f_jmhn 4 13829 10283 = true := by decide +kernel
theorem part_jmh : scan (.fork initial deck) 15 f_jmh 3 829 1027 = true := by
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
    · exact part_jmhh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmhl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmhn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jmif : scan (.fork initial deck) 14 f_jmif 4 5929 10285 = true := by decide +kernel
theorem part_jmigf : scan (.fork initial deck) 13 f_jmigf 5 56929 102865 = true := by decide +kernel
theorem part_jmigg : scan (.fork initial deck) 13 f_jmigg 5 66929 102866 = true := by decide +kernel
theorem part_jmigh : scan (.fork initial deck) 13 f_jmigh 5 76929 102867 = true := by decide +kernel
theorem part_jmigi : scan (.fork initial deck) 13 f_jmigi 5 86929 102868 = true := by decide +kernel
theorem part_jmig : scan (.fork initial deck) 14 f_jmig 4 6929 10286 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmigf
  · apply takeCell
    · decide +kernel
    · exact part_jmigg
  · apply takeCell
    · decide +kernel
    · exact part_jmigh
  · apply takeCell
    · decide +kernel
    · exact part_jmigi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jmih : scan (.fork initial deck) 14 f_jmih 4 7929 10287 = true := by decide +kernel
theorem part_jmii : scan (.fork initial deck) 14 f_jmii 4 8929 10288 = true := by decide +kernel
theorem part_jmil : scan (.fork initial deck) 14 f_jmil 4 11929 10291 = true := by decide +kernel
theorem part_jmio : scan (.fork initial deck) 14 f_jmio 4 14929 10294 = true := by decide +kernel
theorem part_jmip : scan (.fork initial deck) 14 f_jmip 4 15929 10295 = true := by decide +kernel
theorem part_jmi : scan (.fork initial deck) 15 f_jmi 3 929 1028 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmif
  · apply takeCell
    · decide +kernel
    · exact part_jmig
  · apply takeCell
    · decide +kernel
    · exact part_jmih
  · apply takeCell
    · decide +kernel
    · exact part_jmii
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmil
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmio
  · apply takeCell
    · decide +kernel
    · exact part_jmip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jmjj : scan (.fork initial deck) 14 f_jmjj 4 10029 10299 = true := by decide +kernel
theorem part_jmjk : scan (.fork initial deck) 14 f_jmjk 4 11029 10300 = true := by decide +kernel
theorem part_jmjm : scan (.fork initial deck) 14 f_jmjm 4 13029 10302 = true := by decide +kernel
theorem part_jmjn : scan (.fork initial deck) 14 f_jmjn 4 14029 10303 = true := by decide +kernel
theorem part_jmjo : scan (.fork initial deck) 14 f_jmjo 4 15029 10304 = true := by decide +kernel
theorem part_jmjp : scan (.fork initial deck) 14 f_jmjp 4 16029 10305 = true := by decide +kernel
theorem part_jmjq : scan (.fork initial deck) 14 f_jmjq 4 17029 10306 = true := by decide +kernel
theorem part_jmjr : scan (.fork initial deck) 14 f_jmjr 4 18029 10307 = true := by decide +kernel
theorem part_jmj : scan (.fork initial deck) 15 f_jmj 3 1029 1029 = true := by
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
    · exact part_jmjj
  · apply takeCell
    · decide +kernel
    · exact part_jmjk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmjm
  · apply takeCell
    · decide +kernel
    · exact part_jmjn
  · apply takeCell
    · decide +kernel
    · exact part_jmjo
  · apply takeCell
    · decide +kernel
    · exact part_jmjp
  · apply takeCell
    · decide +kernel
    · exact part_jmjq
  · apply takeCell
    · decide +kernel
    · exact part_jmjr
  · decide +kernel

theorem part_jmkl : scan (.fork initial deck) 14 f_jmkl 4 12129 10311 = true := by decide +kernel
theorem part_jmkm : scan (.fork initial deck) 14 f_jmkm 4 13129 10312 = true := by decide +kernel
theorem part_jmkn : scan (.fork initial deck) 14 f_jmkn 4 14129 10313 = true := by decide +kernel
theorem part_jmkp : scan (.fork initial deck) 14 f_jmkp 4 16129 10315 = true := by decide +kernel
theorem part_jmk : scan (.fork initial deck) 15 f_jmk 3 1129 1030 = true := by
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
    · exact part_jmkl
  · apply takeCell
    · decide +kernel
    · exact part_jmkm
  · apply takeCell
    · decide +kernel
    · exact part_jmkn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmkp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jmli : scan (.fork initial deck) 14 f_jmli 4 9229 10318 = true := by decide +kernel
theorem part_jmlj : scan (.fork initial deck) 14 f_jmlj 4 10229 10319 = true := by decide +kernel
theorem part_jmlk : scan (.fork initial deck) 14 f_jmlk 4 11229 10320 = true := by decide +kernel
theorem part_jmll : scan (.fork initial deck) 14 f_jmll 4 12229 10321 = true := by decide +kernel
theorem part_jmlo : scan (.fork initial deck) 14 f_jmlo 4 15229 10324 = true := by decide +kernel
theorem part_jmlq : scan (.fork initial deck) 14 f_jmlq 4 17229 10326 = true := by decide +kernel
theorem part_jmlr : scan (.fork initial deck) 14 f_jmlr 4 18229 10327 = true := by decide +kernel
theorem part_jml : scan (.fork initial deck) 15 f_jml 3 1229 1031 = true := by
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
    · exact part_jmli
  · apply takeCell
    · decide +kernel
    · exact part_jmlj
  · apply takeCell
    · decide +kernel
    · exact part_jmlk
  · apply takeCell
    · decide +kernel
    · exact part_jmll
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmlo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmlq
  · apply takeCell
    · decide +kernel
    · exact part_jmlr
  · decide +kernel

theorem part_jmmj : scan (.fork initial deck) 14 f_jmmj 4 10329 10329 = true := by decide +kernel
theorem part_jmmk : scan (.fork initial deck) 14 f_jmmk 4 11329 10330 = true := by decide +kernel
theorem part_jmmo : scan (.fork initial deck) 14 f_jmmo 4 15329 10334 = true := by decide +kernel
theorem part_jmmq : scan (.fork initial deck) 14 f_jmmq 4 17329 10336 = true := by decide +kernel
theorem part_jmmr : scan (.fork initial deck) 14 f_jmmr 4 18329 10337 = true := by decide +kernel
theorem part_jmms : scan (.fork initial deck) 14 f_jmms 4 19329 10338 = true := by decide +kernel
theorem part_jmm : scan (.fork initial deck) 15 f_jmm 3 1329 1032 = true := by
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
    · exact part_jmmj
  · apply takeCell
    · decide +kernel
    · exact part_jmmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmmq
  · apply takeCell
    · decide +kernel
    · exact part_jmmr
  · apply takeCell
    · decide +kernel
    · exact part_jmms

theorem part_jmn : scan (.fork initial deck) 15 f_jmn 3 1429 1033 = true := by decide +kernel
theorem part_jmr : scan (.fork initial deck) 15 f_jmr 3 1829 1037 = true := by decide +kernel
theorem part_jms : scan (.fork initial deck) 15 f_jms 3 1929 1038 = true := by decide +kernel
theorem part_jm : scan (.fork initial deck) 16 f_jm 2 129 102 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmb
  · apply takeCell
    · decide +kernel
    · exact part_jmc
  · apply takeCell
    · decide +kernel
    · exact part_jmd
  · apply takeCell
    · decide +kernel
    · exact part_jme
  · apply takeCell
    · decide +kernel
    · exact part_jmf
  · apply takeCell
    · decide +kernel
    · exact part_jmg
  · apply takeCell
    · decide +kernel
    · exact part_jmh
  · apply takeCell
    · decide +kernel
    · exact part_jmi
  · apply takeCell
    · decide +kernel
    · exact part_jmj
  · apply takeCell
    · decide +kernel
    · exact part_jmk
  · apply takeCell
    · decide +kernel
    · exact part_jml
  · apply takeCell
    · decide +kernel
    · exact part_jmm
  · apply takeCell
    · decide +kernel
    · exact part_jmn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jmr
  · apply takeCell
    · decide +kernel
    · exact part_jms

theorem part_jnc : scan (.fork initial deck) 15 f_jnc 3 339 1032 = true := by decide +kernel
theorem part_jnd : scan (.fork initial deck) 15 f_jnd 3 439 1033 = true := by decide +kernel
theorem part_jne : scan (.fork initial deck) 15 f_jne 3 539 1034 = true := by decide +kernel
theorem part_jnfb : scan (.fork initial deck) 14 f_jnfb 4 1639 10351 = true := by decide +kernel
theorem part_jnfc : scan (.fork initial deck) 14 f_jnfc 4 2639 10352 = true := by decide +kernel
theorem part_jnfk : scan (.fork initial deck) 14 f_jnfk 4 10639 10360 = true := by decide +kernel
theorem part_jnfl : scan (.fork initial deck) 14 f_jnfl 4 11639 10361 = true := by decide +kernel
theorem part_jnf : scan (.fork initial deck) 15 f_jnf 3 639 1035 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnfb
  · apply takeCell
    · decide +kernel
    · exact part_jnfc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnfk
  · apply takeCell
    · decide +kernel
    · exact part_jnfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jngf : scan (.fork initial deck) 14 f_jngf 4 5739 10365 = true := by decide +kernel
theorem part_jngg : scan (.fork initial deck) 14 f_jngg 4 6739 10366 = true := by decide +kernel
theorem part_jngi : scan (.fork initial deck) 14 f_jngi 4 8739 10368 = true := by decide +kernel
theorem part_jngo : scan (.fork initial deck) 14 f_jngo 4 14739 10374 = true := by decide +kernel
theorem part_jngp : scan (.fork initial deck) 14 f_jngp 4 15739 10375 = true := by decide +kernel
theorem part_jngq : scan (.fork initial deck) 14 f_jngq 4 16739 10376 = true := by decide +kernel
theorem part_jngr : scan (.fork initial deck) 14 f_jngr 4 17739 10377 = true := by decide +kernel
theorem part_jngs : scan (.fork initial deck) 14 f_jngs 4 18739 10378 = true := by decide +kernel
theorem part_jng : scan (.fork initial deck) 15 f_jng 3 739 1036 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jngf
  · apply takeCell
    · decide +kernel
    · exact part_jngg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jngi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jngo
  · apply takeCell
    · decide +kernel
    · exact part_jngp
  · apply takeCell
    · decide +kernel
    · exact part_jngq
  · apply takeCell
    · decide +kernel
    · exact part_jngr
  · apply takeCell
    · decide +kernel
    · exact part_jngs

theorem part_jnhd : scan (.fork initial deck) 14 f_jnhd 4 3839 10373 = true := by decide +kernel
theorem part_jnhe : scan (.fork initial deck) 14 f_jnhe 4 4839 10374 = true := by decide +kernel
theorem part_jnhh : scan (.fork initial deck) 14 f_jnhh 4 7839 10377 = true := by decide +kernel
theorem part_jnhk : scan (.fork initial deck) 14 f_jnhk 4 10839 10380 = true := by decide +kernel
theorem part_jnhl : scan (.fork initial deck) 14 f_jnhl 4 11839 10381 = true := by decide +kernel
theorem part_jnhm : scan (.fork initial deck) 14 f_jnhm 4 12839 10382 = true := by decide +kernel
theorem part_jnh : scan (.fork initial deck) 15 f_jnh 3 839 1037 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnhd
  · apply takeCell
    · decide +kernel
    · exact part_jnhe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnhh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnhk
  · apply takeCell
    · decide +kernel
    · exact part_jnhl
  · apply takeCell
    · decide +kernel
    · exact part_jnhm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jnif : scan (.fork initial deck) 14 f_jnif 4 5939 10385 = true := by decide +kernel
theorem part_jnig : scan (.fork initial deck) 14 f_jnig 4 6939 10386 = true := by decide +kernel
theorem part_jnih : scan (.fork initial deck) 14 f_jnih 4 7939 10387 = true := by decide +kernel
theorem part_jnil : scan (.fork initial deck) 14 f_jnil 4 11939 10391 = true := by decide +kernel
theorem part_jnim : scan (.fork initial deck) 14 f_jnim 4 12939 10392 = true := by decide +kernel
theorem part_jnin : scan (.fork initial deck) 14 f_jnin 4 13939 10393 = true := by decide +kernel
theorem part_jni : scan (.fork initial deck) 15 f_jni 3 939 1038 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnif
  · apply takeCell
    · decide +kernel
    · exact part_jnig
  · apply takeCell
    · decide +kernel
    · exact part_jnih
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnil
  · apply takeCell
    · decide +kernel
    · exact part_jnim
  · apply takeCell
    · decide +kernel
    · exact part_jnin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jnjc : scan (.fork initial deck) 14 f_jnjc 4 3039 10392 = true := by decide +kernel
theorem part_jnjf : scan (.fork initial deck) 14 f_jnjf 4 6039 10395 = true := by decide +kernel
theorem part_jnjj : scan (.fork initial deck) 14 f_jnjj 4 10039 10399 = true := by decide +kernel
theorem part_jnjk : scan (.fork initial deck) 14 f_jnjk 4 11039 10400 = true := by decide +kernel
theorem part_jnjl : scan (.fork initial deck) 14 f_jnjl 4 12039 10401 = true := by decide +kernel
theorem part_jnjm : scan (.fork initial deck) 14 f_jnjm 4 13039 10402 = true := by decide +kernel
theorem part_jnj : scan (.fork initial deck) 15 f_jnj 3 1039 1039 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnjf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnjj
  · apply takeCell
    · decide +kernel
    · exact part_jnjk
  · apply takeCell
    · decide +kernel
    · exact part_jnjl
  · apply takeCell
    · decide +kernel
    · exact part_jnjm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jnk : scan (.fork initial deck) 15 f_jnk 3 1139 1040 = true := by decide +kernel
theorem part_jnl : scan (.fork initial deck) 15 f_jnl 3 1239 1041 = true := by decide +kernel
theorem part_jnm : scan (.fork initial deck) 15 f_jnm 3 1339 1042 = true := by decide +kernel
theorem part_jnng : scan (.fork initial deck) 14 f_jnng 4 7439 10436 = true := by decide +kernel
theorem part_jnni : scan (.fork initial deck) 14 f_jnni 4 9439 10438 = true := by decide +kernel
theorem part_jnnj : scan (.fork initial deck) 14 f_jnnj 4 10439 10439 = true := by decide +kernel
theorem part_jnnk : scan (.fork initial deck) 14 f_jnnk 4 11439 10440 = true := by decide +kernel
theorem part_jnnr : scan (.fork initial deck) 14 f_jnnr 4 18439 10447 = true := by decide +kernel
theorem part_jnns : scan (.fork initial deck) 14 f_jnns 4 19439 10448 = true := by decide +kernel
theorem part_jnn : scan (.fork initial deck) 15 f_jnn 3 1439 1043 = true := by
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
    · exact part_jnng
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnni
  · apply takeCell
    · decide +kernel
    · exact part_jnnj
  · apply takeCell
    · decide +kernel
    · exact part_jnnk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnnr
  · apply takeCell
    · decide +kernel
    · exact part_jnns

theorem part_jnof : scan (.fork initial deck) 14 f_jnof 4 6539 10445 = true := by decide +kernel
theorem part_jnog : scan (.fork initial deck) 14 f_jnog 4 7539 10446 = true := by decide +kernel
theorem part_jnoh : scan (.fork initial deck) 14 f_jnoh 4 8539 10447 = true := by decide +kernel
theorem part_jnoj : scan (.fork initial deck) 14 f_jnoj 4 10539 10449 = true := by decide +kernel
theorem part_jnoo : scan (.fork initial deck) 14 f_jnoo 4 15539 10454 = true := by decide +kernel
theorem part_jnop : scan (.fork initial deck) 14 f_jnop 4 16539 10455 = true := by decide +kernel
theorem part_jno : scan (.fork initial deck) 15 f_jno 3 1539 1044 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnof
  · apply takeCell
    · decide +kernel
    · exact part_jnog
  · apply takeCell
    · decide +kernel
    · exact part_jnoh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnoj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnoo
  · apply takeCell
    · decide +kernel
    · exact part_jnop
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jnpe : scan (.fork initial deck) 14 f_jnpe 4 5639 10454 = true := by decide +kernel
theorem part_jnpm : scan (.fork initial deck) 14 f_jnpm 4 13639 10462 = true := by decide +kernel
theorem part_jnpn : scan (.fork initial deck) 14 f_jnpn 4 14639 10463 = true := by decide +kernel
theorem part_jnpp : scan (.fork initial deck) 14 f_jnpp 4 16639 10465 = true := by decide +kernel
theorem part_jnp : scan (.fork initial deck) 15 f_jnp 3 1639 1045 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnpe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnpm
  · apply takeCell
    · decide +kernel
    · exact part_jnpn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnpp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jnq : scan (.fork initial deck) 15 f_jnq 3 1739 1046 = true := by decide +kernel
theorem part_jnr : scan (.fork initial deck) 15 f_jnr 3 1839 1047 = true := by decide +kernel
theorem part_jns : scan (.fork initial deck) 15 f_jns 3 1939 1048 = true := by decide +kernel
theorem part_jn : scan (.fork initial deck) 16 f_jn 2 139 103 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jnc
  · apply takeCell
    · decide +kernel
    · exact part_jnd
  · apply takeCell
    · decide +kernel
    · exact part_jne
  · apply takeCell
    · decide +kernel
    · exact part_jnf
  · apply takeCell
    · decide +kernel
    · exact part_jng
  · apply takeCell
    · decide +kernel
    · exact part_jnh
  · apply takeCell
    · decide +kernel
    · exact part_jni
  · apply takeCell
    · decide +kernel
    · exact part_jnj
  · apply takeCell
    · decide +kernel
    · exact part_jnk
  · apply takeCell
    · decide +kernel
    · exact part_jnl
  · apply takeCell
    · decide +kernel
    · exact part_jnm
  · apply takeCell
    · decide +kernel
    · exact part_jnn
  · apply takeCell
    · decide +kernel
    · exact part_jno
  · apply takeCell
    · decide +kernel
    · exact part_jnp
  · apply takeCell
    · decide +kernel
    · exact part_jnq
  · apply takeCell
    · decide +kernel
    · exact part_jnr
  · apply takeCell
    · decide +kernel
    · exact part_jns

theorem part_job : scan (.fork initial deck) 15 f_job 3 249 1041 = true := by decide +kernel
theorem part_joca : scan (.fork initial deck) 14 f_joca 4 349 10420 = true := by decide +kernel
theorem part_jocb : scan (.fork initial deck) 14 f_jocb 4 1349 10421 = true := by decide +kernel
theorem part_jocg : scan (.fork initial deck) 14 f_jocg 4 6349 10426 = true := by decide +kernel
theorem part_joch : scan (.fork initial deck) 14 f_joch 4 7349 10427 = true := by decide +kernel
theorem part_jocj : scan (.fork initial deck) 14 f_jocj 4 9349 10429 = true := by decide +kernel
theorem part_jocp : scan (.fork initial deck) 14 f_jocp 4 15349 10435 = true := by decide +kernel
theorem part_jocq : scan (.fork initial deck) 14 f_jocq 4 16349 10436 = true := by decide +kernel
theorem part_jocr : scan (.fork initial deck) 14 f_jocr 4 17349 10437 = true := by decide +kernel
theorem part_joc : scan (.fork initial deck) 15 f_joc 3 349 1042 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_joca
  · apply takeCell
    · decide +kernel
    · exact part_jocb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jocg
  · apply takeCell
    · decide +kernel
    · exact part_joch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jocj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jocp
  · apply takeCell
    · decide +kernel
    · exact part_jocq
  · apply takeCell
    · decide +kernel
    · exact part_jocr
  · decide +kernel

theorem part_jod : scan (.fork initial deck) 15 f_jod 3 449 1043 = true := by decide +kernel
theorem part_joea : scan (.fork initial deck) 14 f_joea 4 549 10440 = true := by decide +kernel
theorem part_joeb : scan (.fork initial deck) 14 f_joeb 4 1549 10441 = true := by decide +kernel
theorem part_joec : scan (.fork initial deck) 14 f_joec 4 2549 10442 = true := by decide +kernel
theorem part_joed : scan (.fork initial deck) 14 f_joed 4 3549 10443 = true := by decide +kernel
theorem part_joei : scan (.fork initial deck) 14 f_joei 4 8549 10448 = true := by decide +kernel
theorem part_joej : scan (.fork initial deck) 14 f_joej 4 9549 10449 = true := by decide +kernel
theorem part_joem : scan (.fork initial deck) 14 f_joem 4 12549 10452 = true := by decide +kernel
theorem part_joe : scan (.fork initial deck) 15 f_joe 3 549 1044 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_joea
  · apply takeCell
    · decide +kernel
    · exact part_joeb
  · apply takeCell
    · decide +kernel
    · exact part_joec
  · apply takeCell
    · decide +kernel
    · exact part_joed
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_joei
  · apply takeCell
    · decide +kernel
    · exact part_joej
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_joem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jofa : scan (.fork initial deck) 14 f_jofa 4 649 10450 = true := by decide +kernel
theorem part_jofb : scan (.fork initial deck) 14 f_jofb 4 1649 10451 = true := by decide +kernel
theorem part_jofc : scan (.fork initial deck) 14 f_jofc 4 2649 10452 = true := by decide +kernel
theorem part_jofe : scan (.fork initial deck) 14 f_jofe 4 4649 10454 = true := by decide +kernel
theorem part_joff : scan (.fork initial deck) 14 f_joff 4 5649 10455 = true := by decide +kernel
theorem part_jofh : scan (.fork initial deck) 14 f_jofh 4 7649 10457 = true := by decide +kernel
theorem part_jofi : scan (.fork initial deck) 14 f_jofi 4 8649 10458 = true := by decide +kernel
theorem part_jofj : scan (.fork initial deck) 14 f_jofj 4 9649 10459 = true := by decide +kernel
theorem part_jof : scan (.fork initial deck) 15 f_jof 3 649 1045 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jofa
  · apply takeCell
    · decide +kernel
    · exact part_jofb
  · apply takeCell
    · decide +kernel
    · exact part_jofc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jofe
  · apply takeCell
    · decide +kernel
    · exact part_joff
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jofh
  · apply takeCell
    · decide +kernel
    · exact part_jofi
  · apply takeCell
    · decide +kernel
    · exact part_jofj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jogb : scan (.fork initial deck) 14 f_jogb 4 1749 10461 = true := by decide +kernel
theorem part_jogc : scan (.fork initial deck) 14 f_jogc 4 2749 10462 = true := by decide +kernel
theorem part_jogd : scan (.fork initial deck) 14 f_jogd 4 3749 10463 = true := by decide +kernel
theorem part_jogf : scan (.fork initial deck) 14 f_jogf 4 5749 10465 = true := by decide +kernel
theorem part_jogg : scan (.fork initial deck) 14 f_jogg 4 6749 10466 = true := by decide +kernel
theorem part_jogh : scan (.fork initial deck) 14 f_jogh 4 7749 10467 = true := by decide +kernel
theorem part_jogi : scan (.fork initial deck) 14 f_jogi 4 8749 10468 = true := by decide +kernel
theorem part_jogj : scan (.fork initial deck) 14 f_jogj 4 9749 10469 = true := by decide +kernel
theorem part_jogk : scan (.fork initial deck) 14 f_jogk 4 10749 10470 = true := by decide +kernel
theorem part_jog : scan (.fork initial deck) 15 f_jog 3 749 1046 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jogb
  · apply takeCell
    · decide +kernel
    · exact part_jogc
  · apply takeCell
    · decide +kernel
    · exact part_jogd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jogf
  · apply takeCell
    · decide +kernel
    · exact part_jogg
  · apply takeCell
    · decide +kernel
    · exact part_jogh
  · apply takeCell
    · decide +kernel
    · exact part_jogi
  · apply takeCell
    · decide +kernel
    · exact part_jogj
  · apply takeCell
    · decide +kernel
    · exact part_jogk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_joh : scan (.fork initial deck) 15 f_joh 3 849 1047 = true := by decide +kernel
theorem part_joi : scan (.fork initial deck) 15 f_joi 3 949 1048 = true := by decide +kernel
theorem part_jojd : scan (.fork initial deck) 14 f_jojd 4 4049 10493 = true := by decide +kernel
theorem part_joje : scan (.fork initial deck) 14 f_joje 4 5049 10494 = true := by decide +kernel
theorem part_jojf : scan (.fork initial deck) 14 f_jojf 4 6049 10495 = true := by decide +kernel
theorem part_jojk : scan (.fork initial deck) 14 f_jojk 4 11049 10500 = true := by decide +kernel
theorem part_jojm : scan (.fork initial deck) 14 f_jojm 4 13049 10502 = true := by decide +kernel
theorem part_jojn : scan (.fork initial deck) 14 f_jojn 4 14049 10503 = true := by decide +kernel
theorem part_jojo : scan (.fork initial deck) 14 f_jojo 4 15049 10504 = true := by decide +kernel
theorem part_jojp : scan (.fork initial deck) 14 f_jojp 4 16049 10505 = true := by decide +kernel
theorem part_jojq : scan (.fork initial deck) 14 f_jojq 4 17049 10506 = true := by decide +kernel
theorem part_jojs : scan (.fork initial deck) 14 f_jojs 4 19049 10508 = true := by decide +kernel
theorem part_joj : scan (.fork initial deck) 15 f_joj 3 1049 1049 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jojd
  · apply takeCell
    · decide +kernel
    · exact part_joje
  · apply takeCell
    · decide +kernel
    · exact part_jojf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jojk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jojm
  · apply takeCell
    · decide +kernel
    · exact part_jojn
  · apply takeCell
    · decide +kernel
    · exact part_jojo
  · apply takeCell
    · decide +kernel
    · exact part_jojp
  · apply takeCell
    · decide +kernel
    · exact part_jojq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jojs

theorem part_joke : scan (.fork initial deck) 14 f_joke 4 5149 10504 = true := by decide +kernel
theorem part_jokf : scan (.fork initial deck) 14 f_jokf 4 6149 10505 = true := by decide +kernel
theorem part_jokg : scan (.fork initial deck) 14 f_jokg 4 7149 10506 = true := by decide +kernel
theorem part_jokh : scan (.fork initial deck) 14 f_jokh 4 8149 10507 = true := by decide +kernel
theorem part_joki : scan (.fork initial deck) 14 f_joki 4 9149 10508 = true := by decide +kernel
theorem part_jokj : scan (.fork initial deck) 14 f_jokj 4 10149 10509 = true := by decide +kernel
theorem part_jokl : scan (.fork initial deck) 14 f_jokl 4 12149 10511 = true := by decide +kernel
theorem part_joko : scan (.fork initial deck) 14 f_joko 4 15149 10514 = true := by decide +kernel
theorem part_jokp : scan (.fork initial deck) 14 f_jokp 4 16149 10515 = true := by decide +kernel
theorem part_jokq : scan (.fork initial deck) 14 f_jokq 4 17149 10516 = true := by decide +kernel
theorem part_jokr : scan (.fork initial deck) 14 f_jokr 4 18149 10517 = true := by decide +kernel
theorem part_jok : scan (.fork initial deck) 15 f_jok 3 1149 1050 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_joke
  · apply takeCell
    · decide +kernel
    · exact part_jokf
  · apply takeCell
    · decide +kernel
    · exact part_jokg
  · apply takeCell
    · decide +kernel
    · exact part_jokh
  · apply takeCell
    · decide +kernel
    · exact part_joki
  · apply takeCell
    · decide +kernel
    · exact part_jokj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jokl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_joko
  · apply takeCell
    · decide +kernel
    · exact part_jokp
  · apply takeCell
    · decide +kernel
    · exact part_jokq
  · apply takeCell
    · decide +kernel
    · exact part_jokr
  · decide +kernel

theorem part_jold : scan (.fork initial deck) 14 f_jold 4 4249 10513 = true := by decide +kernel
theorem part_jole : scan (.fork initial deck) 14 f_jole 4 5249 10514 = true := by decide +kernel
theorem part_jolh : scan (.fork initial deck) 14 f_jolh 4 8249 10517 = true := by decide +kernel
theorem part_joli : scan (.fork initial deck) 14 f_joli 4 9249 10518 = true := by decide +kernel
theorem part_jolj : scan (.fork initial deck) 14 f_jolj 4 10249 10519 = true := by decide +kernel
theorem part_jolk : scan (.fork initial deck) 14 f_jolk 4 11249 10520 = true := by decide +kernel
theorem part_joll : scan (.fork initial deck) 14 f_joll 4 12249 10521 = true := by decide +kernel
theorem part_jolm : scan (.fork initial deck) 14 f_jolm 4 13249 10522 = true := by decide +kernel
theorem part_joln : scan (.fork initial deck) 14 f_joln 4 14249 10523 = true := by decide +kernel
theorem part_jolo : scan (.fork initial deck) 14 f_jolo 4 15249 10524 = true := by decide +kernel
theorem part_jolq : scan (.fork initial deck) 14 f_jolq 4 17249 10526 = true := by decide +kernel
theorem part_jol : scan (.fork initial deck) 15 f_jol 3 1249 1051 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jold
  · apply takeCell
    · decide +kernel
    · exact part_jole
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jolh
  · apply takeCell
    · decide +kernel
    · exact part_joli
  · apply takeCell
    · decide +kernel
    · exact part_jolj
  · apply takeCell
    · decide +kernel
    · exact part_jolk
  · apply takeCell
    · decide +kernel
    · exact part_joll
  · apply takeCell
    · decide +kernel
    · exact part_jolm
  · apply takeCell
    · decide +kernel
    · exact part_joln
  · apply takeCell
    · decide +kernel
    · exact part_jolo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jolq
  · decide +kernel
  · decide +kernel

theorem part_joma : scan (.fork initial deck) 14 f_joma 4 1349 10520 = true := by decide +kernel
theorem part_jomb : scan (.fork initial deck) 14 f_jomb 4 2349 10521 = true := by decide +kernel
theorem part_jomc : scan (.fork initial deck) 14 f_jomc 4 3349 10522 = true := by decide +kernel
theorem part_jomd : scan (.fork initial deck) 14 f_jomd 4 4349 10523 = true := by decide +kernel
theorem part_jomg : scan (.fork initial deck) 14 f_jomg 4 7349 10526 = true := by decide +kernel
theorem part_jomh : scan (.fork initial deck) 14 f_jomh 4 8349 10527 = true := by decide +kernel
theorem part_jomi : scan (.fork initial deck) 14 f_jomi 4 9349 10528 = true := by decide +kernel
theorem part_jomj : scan (.fork initial deck) 14 f_jomj 4 10349 10529 = true := by decide +kernel
theorem part_jomk : scan (.fork initial deck) 14 f_jomk 4 11349 10530 = true := by decide +kernel
theorem part_joml : scan (.fork initial deck) 14 f_joml 4 12349 10531 = true := by decide +kernel
theorem part_jomm : scan (.fork initial deck) 14 f_jomm 4 13349 10532 = true := by decide +kernel
theorem part_jomo : scan (.fork initial deck) 14 f_jomo 4 15349 10534 = true := by decide +kernel
theorem part_jomq : scan (.fork initial deck) 14 f_jomq 4 17349 10536 = true := by decide +kernel
theorem part_jomr : scan (.fork initial deck) 14 f_jomr 4 18349 10537 = true := by decide +kernel
theorem part_jom : scan (.fork initial deck) 15 f_jom 3 1349 1052 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_joma
  · apply takeCell
    · decide +kernel
    · exact part_jomb
  · apply takeCell
    · decide +kernel
    · exact part_jomc
  · apply takeCell
    · decide +kernel
    · exact part_jomd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jomg
  · apply takeCell
    · decide +kernel
    · exact part_jomh
  · apply takeCell
    · decide +kernel
    · exact part_jomi
  · apply takeCell
    · decide +kernel
    · exact part_jomj
  · apply takeCell
    · decide +kernel
    · exact part_jomk
  · apply takeCell
    · decide +kernel
    · exact part_joml
  · apply takeCell
    · decide +kernel
    · exact part_jomm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jomo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jomq
  · apply takeCell
    · decide +kernel
    · exact part_jomr
  · decide +kernel

theorem part_jonh : scan (.fork initial deck) 14 f_jonh 4 8449 10537 = true := by decide +kernel
theorem part_jonj : scan (.fork initial deck) 14 f_jonj 4 10449 10539 = true := by decide +kernel
theorem part_jonk : scan (.fork initial deck) 14 f_jonk 4 11449 10540 = true := by decide +kernel
theorem part_jonl : scan (.fork initial deck) 14 f_jonl 4 12449 10541 = true := by decide +kernel
theorem part_jonm : scan (.fork initial deck) 14 f_jonm 4 13449 10542 = true := by decide +kernel
theorem part_jonn : scan (.fork initial deck) 14 f_jonn 4 14449 10543 = true := by decide +kernel
theorem part_jons : scan (.fork initial deck) 14 f_jons 4 19449 10548 = true := by decide +kernel
theorem part_jon : scan (.fork initial deck) 15 f_jon 3 1449 1053 = true := by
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
    · exact part_jonh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jonj
  · apply takeCell
    · decide +kernel
    · exact part_jonk
  · apply takeCell
    · decide +kernel
    · exact part_jonl
  · apply takeCell
    · decide +kernel
    · exact part_jonm
  · apply takeCell
    · decide +kernel
    · exact part_jonn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jons

theorem part_jooe : scan (.fork initial deck) 14 f_jooe 4 5549 10544 = true := by decide +kernel
theorem part_joof : scan (.fork initial deck) 14 f_joof 4 6549 10545 = true := by decide +kernel
theorem part_jooi : scan (.fork initial deck) 14 f_jooi 4 9549 10548 = true := by decide +kernel
theorem part_jooj : scan (.fork initial deck) 14 f_jooj 4 10549 10549 = true := by decide +kernel
theorem part_jook : scan (.fork initial deck) 14 f_jook 4 11549 10550 = true := by decide +kernel
theorem part_jool : scan (.fork initial deck) 14 f_jool 4 12549 10551 = true := by decide +kernel
theorem part_joom : scan (.fork initial deck) 14 f_joom 4 13549 10552 = true := by decide +kernel
theorem part_joon : scan (.fork initial deck) 14 f_joon 4 14549 10553 = true := by decide +kernel
theorem part_jooo : scan (.fork initial deck) 14 f_jooo 4 15549 10554 = true := by decide +kernel
theorem part_joop : scan (.fork initial deck) 14 f_joop 4 16549 10555 = true := by decide +kernel
theorem part_jooq : scan (.fork initial deck) 14 f_jooq 4 17549 10556 = true := by decide +kernel
theorem part_joor : scan (.fork initial deck) 14 f_joor 4 18549 10557 = true := by decide +kernel
theorem part_joos : scan (.fork initial deck) 14 f_joos 4 19549 10558 = true := by decide +kernel
theorem part_joo : scan (.fork initial deck) 15 f_joo 3 1549 1054 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jooe
  · apply takeCell
    · decide +kernel
    · exact part_joof
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jooi
  · apply takeCell
    · decide +kernel
    · exact part_jooj
  · apply takeCell
    · decide +kernel
    · exact part_jook
  · apply takeCell
    · decide +kernel
    · exact part_jool
  · apply takeCell
    · decide +kernel
    · exact part_joom
  · apply takeCell
    · decide +kernel
    · exact part_joon
  · apply takeCell
    · decide +kernel
    · exact part_jooo
  · apply takeCell
    · decide +kernel
    · exact part_joop
  · apply takeCell
    · decide +kernel
    · exact part_jooq
  · apply takeCell
    · decide +kernel
    · exact part_joor
  · apply takeCell
    · decide +kernel
    · exact part_joos

theorem part_jop : scan (.fork initial deck) 15 f_jop 3 1649 1055 = true := by decide +kernel
theorem part_joqe : scan (.fork initial deck) 14 f_joqe 4 5749 10564 = true := by decide +kernel
theorem part_joqf : scan (.fork initial deck) 14 f_joqf 4 6749 10565 = true := by decide +kernel
theorem part_joqi : scan (.fork initial deck) 14 f_joqi 4 9749 10568 = true := by decide +kernel
theorem part_joqj : scan (.fork initial deck) 14 f_joqj 4 10749 10569 = true := by decide +kernel
theorem part_joq : scan (.fork initial deck) 15 f_joq 3 1749 1056 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_joqe
  · apply takeCell
    · decide +kernel
    · exact part_joqf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_joqi
  · apply takeCell
    · decide +kernel
    · exact part_joqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jos : scan (.fork initial deck) 15 f_jos 3 1949 1058 = true := by decide +kernel
theorem part_jo : scan (.fork initial deck) 16 f_jo 2 149 104 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_job
  · apply takeCell
    · decide +kernel
    · exact part_joc
  · apply takeCell
    · decide +kernel
    · exact part_jod
  · apply takeCell
    · decide +kernel
    · exact part_joe
  · apply takeCell
    · decide +kernel
    · exact part_jof
  · apply takeCell
    · decide +kernel
    · exact part_jog
  · apply takeCell
    · decide +kernel
    · exact part_joh
  · apply takeCell
    · decide +kernel
    · exact part_joi
  · apply takeCell
    · decide +kernel
    · exact part_joj
  · apply takeCell
    · decide +kernel
    · exact part_jok
  · apply takeCell
    · decide +kernel
    · exact part_jol
  · apply takeCell
    · decide +kernel
    · exact part_jom
  · apply takeCell
    · decide +kernel
    · exact part_jon
  · apply takeCell
    · decide +kernel
    · exact part_joo
  · apply takeCell
    · decide +kernel
    · exact part_jop
  · apply takeCell
    · decide +kernel
    · exact part_joq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jos

theorem part_jpaa : scan (.fork initial deck) 14 f_jpaa 4 159 10500 = true := by decide +kernel
theorem part_jpab : scan (.fork initial deck) 14 f_jpab 4 1159 10501 = true := by decide +kernel
theorem part_jpac : scan (.fork initial deck) 14 f_jpac 4 2159 10502 = true := by decide +kernel
theorem part_jpad : scan (.fork initial deck) 14 f_jpad 4 3159 10503 = true := by decide +kernel
theorem part_jpae : scan (.fork initial deck) 14 f_jpae 4 4159 10504 = true := by decide +kernel
theorem part_jpai : scan (.fork initial deck) 14 f_jpai 4 8159 10508 = true := by decide +kernel
theorem part_jpaj : scan (.fork initial deck) 14 f_jpaj 4 9159 10509 = true := by decide +kernel
theorem part_jpak : scan (.fork initial deck) 14 f_jpak 4 10159 10510 = true := by decide +kernel
theorem part_jpam : scan (.fork initial deck) 14 f_jpam 4 12159 10512 = true := by decide +kernel
theorem part_jpar : scan (.fork initial deck) 14 f_jpar 4 17159 10517 = true := by decide +kernel
theorem part_jpas : scan (.fork initial deck) 14 f_jpas 4 18159 10518 = true := by decide +kernel
theorem part_jpa : scan (.fork initial deck) 15 f_jpa 3 159 1050 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jpaa
  · apply takeCell
    · decide +kernel
    · exact part_jpab
  · apply takeCell
    · decide +kernel
    · exact part_jpac
  · apply takeCell
    · decide +kernel
    · exact part_jpad
  · apply takeCell
    · decide +kernel
    · exact part_jpae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpai
  · apply takeCell
    · decide +kernel
    · exact part_jpaj
  · apply takeCell
    · decide +kernel
    · exact part_jpak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpar
  · apply takeCell
    · decide +kernel
    · exact part_jpas

theorem part_jpb : scan (.fork initial deck) 15 f_jpb 3 259 1051 = true := by decide +kernel
theorem part_jpc : scan (.fork initial deck) 15 f_jpc 3 359 1052 = true := by decide +kernel
theorem part_jpdb : scan (.fork initial deck) 14 f_jpdb 4 1459 10531 = true := by decide +kernel
theorem part_jpdd : scan (.fork initial deck) 14 f_jpdd 4 3459 10533 = true := by decide +kernel
theorem part_jpde : scan (.fork initial deck) 14 f_jpde 4 4459 10534 = true := by decide +kernel
theorem part_jpdf : scan (.fork initial deck) 14 f_jpdf 4 5459 10535 = true := by decide +kernel
theorem part_jpdh : scan (.fork initial deck) 14 f_jpdh 4 7459 10537 = true := by decide +kernel
theorem part_jpdi : scan (.fork initial deck) 14 f_jpdi 4 8459 10538 = true := by decide +kernel
theorem part_jpdm : scan (.fork initial deck) 14 f_jpdm 4 12459 10542 = true := by decide +kernel
theorem part_jpdn : scan (.fork initial deck) 14 f_jpdn 4 13459 10543 = true := by decide +kernel
theorem part_jpdq : scan (.fork initial deck) 14 f_jpdq 4 16459 10546 = true := by decide +kernel
theorem part_jpdr : scan (.fork initial deck) 14 f_jpdr 4 17459 10547 = true := by decide +kernel
theorem part_jpd : scan (.fork initial deck) 15 f_jpd 3 459 1053 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpdb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpdd
  · apply takeCell
    · decide +kernel
    · exact part_jpde
  · apply takeCell
    · decide +kernel
    · exact part_jpdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpdh
  · apply takeCell
    · decide +kernel
    · exact part_jpdi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpdm
  · apply takeCell
    · decide +kernel
    · exact part_jpdn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpdq
  · apply takeCell
    · decide +kernel
    · exact part_jpdr
  · decide +kernel

theorem part_jpe : scan (.fork initial deck) 15 f_jpe 3 559 1054 = true := by decide +kernel
theorem part_jpf : scan (.fork initial deck) 15 f_jpf 3 659 1055 = true := by decide +kernel
theorem part_jpga : scan (.fork initial deck) 14 f_jpga 4 759 10560 = true := by decide +kernel
theorem part_jpgb : scan (.fork initial deck) 14 f_jpgb 4 1759 10561 = true := by decide +kernel
theorem part_jpgd : scan (.fork initial deck) 14 f_jpgd 4 3759 10563 = true := by decide +kernel
theorem part_jpge : scan (.fork initial deck) 14 f_jpge 4 4759 10564 = true := by decide +kernel
theorem part_jpgf : scan (.fork initial deck) 14 f_jpgf 4 5759 10565 = true := by decide +kernel
theorem part_jpgg : scan (.fork initial deck) 14 f_jpgg 4 6759 10566 = true := by decide +kernel
theorem part_jpgh : scan (.fork initial deck) 14 f_jpgh 4 7759 10567 = true := by decide +kernel
theorem part_jpgi : scan (.fork initial deck) 14 f_jpgi 4 8759 10568 = true := by decide +kernel
theorem part_jpg : scan (.fork initial deck) 15 f_jpg 3 759 1056 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jpga
  · apply takeCell
    · decide +kernel
    · exact part_jpgb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpgd
  · apply takeCell
    · decide +kernel
    · exact part_jpge
  · apply takeCell
    · decide +kernel
    · exact part_jpgf
  · apply takeCell
    · decide +kernel
    · exact part_jpgg
  · apply takeCell
    · decide +kernel
    · exact part_jpgh
  · apply takeCell
    · decide +kernel
    · exact part_jpgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jph : scan (.fork initial deck) 15 f_jph 3 859 1057 = true := by decide +kernel
theorem part_jpib : scan (.fork initial deck) 14 f_jpib 4 1959 10581 = true := by decide +kernel
theorem part_jpic : scan (.fork initial deck) 14 f_jpic 4 2959 10582 = true := by decide +kernel
theorem part_jpif : scan (.fork initial deck) 14 f_jpif 4 5959 10585 = true := by decide +kernel
theorem part_jpih : scan (.fork initial deck) 14 f_jpih 4 7959 10587 = true := by decide +kernel
theorem part_jpij : scan (.fork initial deck) 14 f_jpij 4 9959 10589 = true := by decide +kernel
theorem part_jpik : scan (.fork initial deck) 14 f_jpik 4 10959 10590 = true := by decide +kernel
theorem part_jpi : scan (.fork initial deck) 15 f_jpi 3 959 1058 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpib
  · apply takeCell
    · decide +kernel
    · exact part_jpic
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpif
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpih
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpij
  · apply takeCell
    · decide +kernel
    · exact part_jpik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jpjd : scan (.fork initial deck) 14 f_jpjd 4 4059 10593 = true := by decide +kernel
theorem part_jpje : scan (.fork initial deck) 14 f_jpje 4 5059 10594 = true := by decide +kernel
theorem part_jpjf : scan (.fork initial deck) 14 f_jpjf 4 6059 10595 = true := by decide +kernel
theorem part_jpjh : scan (.fork initial deck) 14 f_jpjh 4 8059 10597 = true := by decide +kernel
theorem part_jpji : scan (.fork initial deck) 14 f_jpji 4 9059 10598 = true := by decide +kernel
theorem part_jpjj : scan (.fork initial deck) 14 f_jpjj 4 10059 10599 = true := by decide +kernel
theorem part_jpjk : scan (.fork initial deck) 14 f_jpjk 4 11059 10600 = true := by decide +kernel
theorem part_jpjl : scan (.fork initial deck) 14 f_jpjl 4 12059 10601 = true := by decide +kernel
theorem part_jpjp : scan (.fork initial deck) 14 f_jpjp 4 16059 10605 = true := by decide +kernel
theorem part_jpjq : scan (.fork initial deck) 14 f_jpjq 4 17059 10606 = true := by decide +kernel
theorem part_jpj : scan (.fork initial deck) 15 f_jpj 3 1059 1059 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpjd
  · apply takeCell
    · decide +kernel
    · exact part_jpje
  · apply takeCell
    · decide +kernel
    · exact part_jpjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpjh
  · apply takeCell
    · decide +kernel
    · exact part_jpji
  · apply takeCell
    · decide +kernel
    · exact part_jpjj
  · apply takeCell
    · decide +kernel
    · exact part_jpjk
  · apply takeCell
    · decide +kernel
    · exact part_jpjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpjp
  · apply takeCell
    · decide +kernel
    · exact part_jpjq
  · decide +kernel
  · decide +kernel

theorem part_jpke : scan (.fork initial deck) 14 f_jpke 4 5159 10604 = true := by decide +kernel
theorem part_jpkf : scan (.fork initial deck) 14 f_jpkf 4 6159 10605 = true := by decide +kernel
theorem part_jpkh : scan (.fork initial deck) 14 f_jpkh 4 8159 10607 = true := by decide +kernel
theorem part_jpkj : scan (.fork initial deck) 14 f_jpkj 4 10159 10609 = true := by decide +kernel
theorem part_jpkk : scan (.fork initial deck) 14 f_jpkk 4 11159 10610 = true := by decide +kernel
theorem part_jpkn : scan (.fork initial deck) 14 f_jpkn 4 14159 10613 = true := by decide +kernel
theorem part_jpko : scan (.fork initial deck) 14 f_jpko 4 15159 10614 = true := by decide +kernel
theorem part_jpk : scan (.fork initial deck) 15 f_jpk 3 1159 1060 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpke
  · apply takeCell
    · decide +kernel
    · exact part_jpkf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpkj
  · apply takeCell
    · decide +kernel
    · exact part_jpkk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpkn
  · apply takeCell
    · decide +kernel
    · exact part_jpko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jpl : scan (.fork initial deck) 15 f_jpl 3 1259 1061 = true := by decide +kernel
theorem part_jpml : scan (.fork initial deck) 14 f_jpml 4 12359 10631 = true := by decide +kernel
theorem part_jpmm : scan (.fork initial deck) 14 f_jpmm 4 13359 10632 = true := by decide +kernel
theorem part_jpmn : scan (.fork initial deck) 14 f_jpmn 4 14359 10633 = true := by decide +kernel
theorem part_jpmp : scan (.fork initial deck) 14 f_jpmp 4 16359 10635 = true := by decide +kernel
theorem part_jpm : scan (.fork initial deck) 15 f_jpm 3 1359 1062 = true := by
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
    · exact part_jpml
  · apply takeCell
    · decide +kernel
    · exact part_jpmm
  · apply takeCell
    · decide +kernel
    · exact part_jpmn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpmp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jpnj : scan (.fork initial deck) 14 f_jpnj 4 10459 10639 = true := by decide +kernel
theorem part_jpnk : scan (.fork initial deck) 14 f_jpnk 4 11459 10640 = true := by decide +kernel
theorem part_jpnn : scan (.fork initial deck) 14 f_jpnn 4 14459 10643 = true := by decide +kernel
theorem part_jpno : scan (.fork initial deck) 14 f_jpno 4 15459 10644 = true := by decide +kernel
theorem part_jpn : scan (.fork initial deck) 15 f_jpn 3 1459 1063 = true := by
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
    · exact part_jpnj
  · apply takeCell
    · decide +kernel
    · exact part_jpnk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpnn
  · apply takeCell
    · decide +kernel
    · exact part_jpno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jpoi : scan (.fork initial deck) 14 f_jpoi 4 9559 10648 = true := by decide +kernel
theorem part_jpoj : scan (.fork initial deck) 14 f_jpoj 4 10559 10649 = true := by decide +kernel
theorem part_jpok : scan (.fork initial deck) 14 f_jpok 4 11559 10650 = true := by decide +kernel
theorem part_jpol : scan (.fork initial deck) 14 f_jpol 4 12559 10651 = true := by decide +kernel
theorem part_jpon : scan (.fork initial deck) 14 f_jpon 4 14559 10653 = true := by decide +kernel
theorem part_jpop : scan (.fork initial deck) 14 f_jpop 4 16559 10655 = true := by decide +kernel
theorem part_jpoq : scan (.fork initial deck) 14 f_jpoq 4 17559 10656 = true := by decide +kernel
theorem part_jpor : scan (.fork initial deck) 14 f_jpor 4 18559 10657 = true := by decide +kernel
theorem part_jpo : scan (.fork initial deck) 15 f_jpo 3 1559 1064 = true := by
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
    · exact part_jpoi
  · apply takeCell
    · decide +kernel
    · exact part_jpoj
  · apply takeCell
    · decide +kernel
    · exact part_jpok
  · apply takeCell
    · decide +kernel
    · exact part_jpol
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpon
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpop
  · apply takeCell
    · decide +kernel
    · exact part_jpoq
  · apply takeCell
    · decide +kernel
    · exact part_jpor
  · decide +kernel

theorem part_jppj : scan (.fork initial deck) 14 f_jppj 4 10659 10659 = true := by decide +kernel
theorem part_jppl : scan (.fork initial deck) 14 f_jppl 4 12659 10661 = true := by decide +kernel
theorem part_jppm : scan (.fork initial deck) 14 f_jppm 4 13659 10662 = true := by decide +kernel
theorem part_jppn : scan (.fork initial deck) 14 f_jppn 4 14659 10663 = true := by decide +kernel
theorem part_jppo : scan (.fork initial deck) 14 f_jppo 4 15659 10664 = true := by decide +kernel
theorem part_jpp : scan (.fork initial deck) 15 f_jpp 3 1659 1065 = true := by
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
    · exact part_jppj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jppl
  · apply takeCell
    · decide +kernel
    · exact part_jppm
  · apply takeCell
    · decide +kernel
    · exact part_jppn
  · apply takeCell
    · decide +kernel
    · exact part_jppo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jpqa : scan (.fork initial deck) 14 f_jpqa 4 1759 10660 = true := by decide +kernel
theorem part_jpqc : scan (.fork initial deck) 14 f_jpqc 4 3759 10662 = true := by decide +kernel
theorem part_jpqi : scan (.fork initial deck) 14 f_jpqi 4 9759 10668 = true := by decide +kernel
theorem part_jpqq : scan (.fork initial deck) 14 f_jpqq 4 17759 10676 = true := by decide +kernel
theorem part_jpqr : scan (.fork initial deck) 14 f_jpqr 4 18759 10677 = true := by decide +kernel
theorem part_jpq : scan (.fork initial deck) 15 f_jpq 3 1759 1066 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jpqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpqc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jpqq
  · apply takeCell
    · decide +kernel
    · exact part_jpqr
  · decide +kernel

theorem part_jp : scan (.fork initial deck) 16 f_jp 2 159 105 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jpa
  · apply takeCell
    · decide +kernel
    · exact part_jpb
  · apply takeCell
    · decide +kernel
    · exact part_jpc
  · apply takeCell
    · decide +kernel
    · exact part_jpd
  · apply takeCell
    · decide +kernel
    · exact part_jpe
  · apply takeCell
    · decide +kernel
    · exact part_jpf
  · apply takeCell
    · decide +kernel
    · exact part_jpg
  · apply takeCell
    · decide +kernel
    · exact part_jph
  · apply takeCell
    · decide +kernel
    · exact part_jpi
  · apply takeCell
    · decide +kernel
    · exact part_jpj
  · apply takeCell
    · decide +kernel
    · exact part_jpk
  · apply takeCell
    · decide +kernel
    · exact part_jpl
  · apply takeCell
    · decide +kernel
    · exact part_jpm
  · apply takeCell
    · decide +kernel
    · exact part_jpn
  · apply takeCell
    · decide +kernel
    · exact part_jpo
  · apply takeCell
    · decide +kernel
    · exact part_jpp
  · apply takeCell
    · decide +kernel
    · exact part_jpq
  · decide +kernel
  · decide +kernel

theorem part_jqc : scan (.fork initial deck) 15 f_jqc 3 369 1062 = true := by decide +kernel
theorem part_jqd : scan (.fork initial deck) 15 f_jqd 3 469 1063 = true := by decide +kernel
theorem part_jqe : scan (.fork initial deck) 15 f_jqe 3 569 1064 = true := by decide +kernel
theorem part_jqf : scan (.fork initial deck) 15 f_jqf 3 669 1065 = true := by decide +kernel
theorem part_jqg : scan (.fork initial deck) 15 f_jqg 3 769 1066 = true := by decide +kernel
theorem part_jqh : scan (.fork initial deck) 15 f_jqh 3 869 1067 = true := by decide +kernel
theorem part_jqi : scan (.fork initial deck) 15 f_jqi 3 969 1068 = true := by decide +kernel
theorem part_jqj : scan (.fork initial deck) 15 f_jqj 3 1069 1069 = true := by decide +kernel
theorem part_jqk : scan (.fork initial deck) 15 f_jqk 3 1169 1070 = true := by decide +kernel
theorem part_jql : scan (.fork initial deck) 15 f_jql 3 1269 1071 = true := by decide +kernel
theorem part_jqme : scan (.fork initial deck) 14 f_jqme 4 5369 10724 = true := by decide +kernel
theorem part_jqmg : scan (.fork initial deck) 14 f_jqmg 4 7369 10726 = true := by decide +kernel
theorem part_jqmh : scan (.fork initial deck) 14 f_jqmh 4 8369 10727 = true := by decide +kernel
theorem part_jqmj : scan (.fork initial deck) 14 f_jqmj 4 10369 10729 = true := by decide +kernel
theorem part_jqmk : scan (.fork initial deck) 14 f_jqmk 4 11369 10730 = true := by decide +kernel
theorem part_jqm : scan (.fork initial deck) 15 f_jqm 3 1369 1072 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqmg
  · apply takeCell
    · decide +kernel
    · exact part_jqmh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqmj
  · apply takeCell
    · decide +kernel
    · exact part_jqmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jqng : scan (.fork initial deck) 14 f_jqng 4 7469 10736 = true := by decide +kernel
theorem part_jqnl : scan (.fork initial deck) 14 f_jqnl 4 12469 10741 = true := by decide +kernel
theorem part_jqnn : scan (.fork initial deck) 14 f_jqnn 4 14469 10743 = true := by decide +kernel
theorem part_jqnp : scan (.fork initial deck) 14 f_jqnp 4 16469 10745 = true := by decide +kernel
theorem part_jqnq : scan (.fork initial deck) 14 f_jqnq 4 17469 10746 = true := by decide +kernel
theorem part_jqn : scan (.fork initial deck) 15 f_jqn 3 1469 1073 = true := by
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
    · exact part_jqng
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqnl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqnn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqnp
  · apply takeCell
    · decide +kernel
    · exact part_jqnq
  · decide +kernel
  · decide +kernel

theorem part_jqob : scan (.fork initial deck) 14 f_jqob 4 2569 10741 = true := by decide +kernel
theorem part_jqoe : scan (.fork initial deck) 14 f_jqoe 4 5569 10744 = true := by decide +kernel
theorem part_jqof : scan (.fork initial deck) 14 f_jqof 4 6569 10745 = true := by decide +kernel
theorem part_jqoi : scan (.fork initial deck) 14 f_jqoi 4 9569 10748 = true := by decide +kernel
theorem part_jqoj : scan (.fork initial deck) 14 f_jqoj 4 10569 10749 = true := by decide +kernel
theorem part_jqom : scan (.fork initial deck) 14 f_jqom 4 13569 10752 = true := by decide +kernel
theorem part_jqoo : scan (.fork initial deck) 14 f_jqoo 4 15569 10754 = true := by decide +kernel
theorem part_jqo : scan (.fork initial deck) 15 f_jqo 3 1569 1074 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqob
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqoe
  · apply takeCell
    · decide +kernel
    · exact part_jqof
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqoi
  · apply takeCell
    · decide +kernel
    · exact part_jqoj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jqp : scan (.fork initial deck) 15 f_jqp 3 1669 1075 = true := by decide +kernel
theorem part_jqq : scan (.fork initial deck) 15 f_jqq 3 1769 1076 = true := by decide +kernel
theorem part_jqs : scan (.fork initial deck) 15 f_jqs 3 1969 1078 = true := by decide +kernel
theorem part_jq : scan (.fork initial deck) 16 f_jq 2 169 106 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqc
  · apply takeCell
    · decide +kernel
    · exact part_jqd
  · apply takeCell
    · decide +kernel
    · exact part_jqe
  · apply takeCell
    · decide +kernel
    · exact part_jqf
  · apply takeCell
    · decide +kernel
    · exact part_jqg
  · apply takeCell
    · decide +kernel
    · exact part_jqh
  · apply takeCell
    · decide +kernel
    · exact part_jqi
  · apply takeCell
    · decide +kernel
    · exact part_jqj
  · apply takeCell
    · decide +kernel
    · exact part_jqk
  · apply takeCell
    · decide +kernel
    · exact part_jql
  · apply takeCell
    · decide +kernel
    · exact part_jqm
  · apply takeCell
    · decide +kernel
    · exact part_jqn
  · apply takeCell
    · decide +kernel
    · exact part_jqo
  · apply takeCell
    · decide +kernel
    · exact part_jqp
  · apply takeCell
    · decide +kernel
    · exact part_jqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jqs

theorem part_jrb : scan (.fork initial deck) 15 f_jrb 3 279 1071 = true := by decide +kernel
theorem part_jrc : scan (.fork initial deck) 15 f_jrc 3 379 1072 = true := by decide +kernel
theorem part_jrdh : scan (.fork initial deck) 14 f_jrdh 4 7479 10737 = true := by decide +kernel
theorem part_jrdi : scan (.fork initial deck) 14 f_jrdi 4 8479 10738 = true := by decide +kernel
theorem part_jrdj : scan (.fork initial deck) 14 f_jrdj 4 9479 10739 = true := by decide +kernel
theorem part_jrdq : scan (.fork initial deck) 14 f_jrdq 4 16479 10746 = true := by decide +kernel
theorem part_jrdr : scan (.fork initial deck) 14 f_jrdr 4 17479 10747 = true := by decide +kernel
theorem part_jrds : scan (.fork initial deck) 14 f_jrds 4 18479 10748 = true := by decide +kernel
theorem part_jrd : scan (.fork initial deck) 15 f_jrd 3 479 1073 = true := by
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
    · exact part_jrdh
  · apply takeCell
    · decide +kernel
    · exact part_jrdi
  · apply takeCell
    · decide +kernel
    · exact part_jrdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrdq
  · apply takeCell
    · decide +kernel
    · exact part_jrdr
  · apply takeCell
    · decide +kernel
    · exact part_jrds

theorem part_jre : scan (.fork initial deck) 15 f_jre 3 579 1074 = true := by decide +kernel
theorem part_jrff : scan (.fork initial deck) 14 f_jrff 4 5679 10755 = true := by decide +kernel
theorem part_jrfg : scan (.fork initial deck) 14 f_jrfg 4 6679 10756 = true := by decide +kernel
theorem part_jrfh : scan (.fork initial deck) 14 f_jrfh 4 7679 10757 = true := by decide +kernel
theorem part_jrfj : scan (.fork initial deck) 14 f_jrfj 4 9679 10759 = true := by decide +kernel
theorem part_jrfn : scan (.fork initial deck) 14 f_jrfn 4 13679 10763 = true := by decide +kernel
theorem part_jrfo : scan (.fork initial deck) 14 f_jrfo 4 14679 10764 = true := by decide +kernel
theorem part_jrfp : scan (.fork initial deck) 14 f_jrfp 4 15679 10765 = true := by decide +kernel
theorem part_jrfq : scan (.fork initial deck) 14 f_jrfq 4 16679 10766 = true := by decide +kernel
theorem part_jrfr : scan (.fork initial deck) 14 f_jrfr 4 17679 10767 = true := by decide +kernel
theorem part_jrf : scan (.fork initial deck) 15 f_jrf 3 679 1075 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrff
  · apply takeCell
    · decide +kernel
    · exact part_jrfg
  · apply takeCell
    · decide +kernel
    · exact part_jrfh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrfn
  · apply takeCell
    · decide +kernel
    · exact part_jrfo
  · apply takeCell
    · decide +kernel
    · exact part_jrfp
  · apply takeCell
    · decide +kernel
    · exact part_jrfq
  · apply takeCell
    · decide +kernel
    · exact part_jrfr
  · decide +kernel

theorem part_jrg : scan (.fork initial deck) 15 f_jrg 3 779 1076 = true := by decide +kernel
theorem part_jrh : scan (.fork initial deck) 15 f_jrh 3 879 1077 = true := by decide +kernel
theorem part_jri : scan (.fork initial deck) 15 f_jri 3 979 1078 = true := by decide +kernel
theorem part_jrj : scan (.fork initial deck) 15 f_jrj 3 1079 1079 = true := by decide +kernel
theorem part_jrk : scan (.fork initial deck) 15 f_jrk 3 1179 1080 = true := by decide +kernel
theorem part_jrl : scan (.fork initial deck) 15 f_jrl 3 1279 1081 = true := by decide +kernel
theorem part_jrm : scan (.fork initial deck) 15 f_jrm 3 1379 1082 = true := by decide +kernel
theorem part_jrnf : scan (.fork initial deck) 14 f_jrnf 4 6479 10835 = true := by decide +kernel
theorem part_jrnj : scan (.fork initial deck) 14 f_jrnj 4 10479 10839 = true := by decide +kernel
theorem part_jrnk : scan (.fork initial deck) 14 f_jrnk 4 11479 10840 = true := by decide +kernel
theorem part_jrnn : scan (.fork initial deck) 14 f_jrnn 4 14479 10843 = true := by decide +kernel
theorem part_jrno : scan (.fork initial deck) 14 f_jrno 4 15479 10844 = true := by decide +kernel
theorem part_jrn : scan (.fork initial deck) 15 f_jrn 3 1479 1083 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrnf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrnj
  · apply takeCell
    · decide +kernel
    · exact part_jrnk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrnn
  · apply takeCell
    · decide +kernel
    · exact part_jrno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jro : scan (.fork initial deck) 15 f_jro 3 1579 1084 = true := by decide +kernel
theorem part_jrp : scan (.fork initial deck) 15 f_jrp 3 1679 1085 = true := by decide +kernel
theorem part_jrq : scan (.fork initial deck) 15 f_jrq 3 1779 1086 = true := by decide +kernel
theorem part_jrr : scan (.fork initial deck) 15 f_jrr 3 1879 1087 = true := by decide +kernel
theorem part_jrs : scan (.fork initial deck) 15 f_jrs 3 1979 1088 = true := by decide +kernel
theorem part_jr : scan (.fork initial deck) 16 f_jr 2 179 107 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jrb
  · apply takeCell
    · decide +kernel
    · exact part_jrc
  · apply takeCell
    · decide +kernel
    · exact part_jrd
  · apply takeCell
    · decide +kernel
    · exact part_jre
  · apply takeCell
    · decide +kernel
    · exact part_jrf
  · apply takeCell
    · decide +kernel
    · exact part_jrg
  · apply takeCell
    · decide +kernel
    · exact part_jrh
  · apply takeCell
    · decide +kernel
    · exact part_jri
  · apply takeCell
    · decide +kernel
    · exact part_jrj
  · apply takeCell
    · decide +kernel
    · exact part_jrk
  · apply takeCell
    · decide +kernel
    · exact part_jrl
  · apply takeCell
    · decide +kernel
    · exact part_jrm
  · apply takeCell
    · decide +kernel
    · exact part_jrn
  · apply takeCell
    · decide +kernel
    · exact part_jro
  · apply takeCell
    · decide +kernel
    · exact part_jrp
  · apply takeCell
    · decide +kernel
    · exact part_jrq
  · apply takeCell
    · decide +kernel
    · exact part_jrr
  · apply takeCell
    · decide +kernel
    · exact part_jrs

theorem part_jsi : scan (.fork initial deck) 15 f_jsi 3 989 1088 = true := by decide +kernel
theorem part_jsj : scan (.fork initial deck) 15 f_jsj 3 1089 1089 = true := by decide +kernel
theorem part_jska : scan (.fork initial deck) 14 f_jska 4 1189 10900 = true := by decide +kernel
theorem part_jskb : scan (.fork initial deck) 14 f_jskb 4 2189 10901 = true := by decide +kernel
theorem part_jskc : scan (.fork initial deck) 14 f_jskc 4 3189 10902 = true := by decide +kernel
theorem part_jskd : scan (.fork initial deck) 14 f_jskd 4 4189 10903 = true := by decide +kernel
theorem part_jske : scan (.fork initial deck) 14 f_jske 4 5189 10904 = true := by decide +kernel
theorem part_jskf : scan (.fork initial deck) 14 f_jskf 4 6189 10905 = true := by decide +kernel
theorem part_jskg : scan (.fork initial deck) 14 f_jskg 4 7189 10906 = true := by decide +kernel
theorem part_jski : scan (.fork initial deck) 14 f_jski 4 9189 10908 = true := by decide +kernel
theorem part_jskj : scan (.fork initial deck) 14 f_jskj 4 10189 10909 = true := by decide +kernel
theorem part_jskk : scan (.fork initial deck) 14 f_jskk 4 11189 10910 = true := by decide +kernel
theorem part_jskl : scan (.fork initial deck) 14 f_jskl 4 12189 10911 = true := by decide +kernel
theorem part_jsk : scan (.fork initial deck) 15 f_jsk 3 1189 1090 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_jska
  · apply takeCell
    · decide +kernel
    · exact part_jskb
  · apply takeCell
    · decide +kernel
    · exact part_jskc
  · apply takeCell
    · decide +kernel
    · exact part_jskd
  · apply takeCell
    · decide +kernel
    · exact part_jske
  · apply takeCell
    · decide +kernel
    · exact part_jskf
  · apply takeCell
    · decide +kernel
    · exact part_jskg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jski
  · apply takeCell
    · decide +kernel
    · exact part_jskj
  · apply takeCell
    · decide +kernel
    · exact part_jskk
  · apply takeCell
    · decide +kernel
    · exact part_jskl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jslb : scan (.fork initial deck) 14 f_jslb 4 2289 10911 = true := by decide +kernel
theorem part_jslc : scan (.fork initial deck) 14 f_jslc 4 3289 10912 = true := by decide +kernel
theorem part_jsld : scan (.fork initial deck) 14 f_jsld 4 4289 10913 = true := by decide +kernel
theorem part_jsle : scan (.fork initial deck) 14 f_jsle 4 5289 10914 = true := by decide +kernel
theorem part_jslf : scan (.fork initial deck) 14 f_jslf 4 6289 10915 = true := by decide +kernel
theorem part_jslg : scan (.fork initial deck) 14 f_jslg 4 7289 10916 = true := by decide +kernel
theorem part_jslh : scan (.fork initial deck) 14 f_jslh 4 8289 10917 = true := by decide +kernel
theorem part_jsli : scan (.fork initial deck) 14 f_jsli 4 9289 10918 = true := by decide +kernel
theorem part_jslj : scan (.fork initial deck) 14 f_jslj 4 10289 10919 = true := by decide +kernel
theorem part_jslk : scan (.fork initial deck) 14 f_jslk 4 11289 10920 = true := by decide +kernel
theorem part_jsl : scan (.fork initial deck) 15 f_jsl 3 1289 1091 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jslb
  · apply takeCell
    · decide +kernel
    · exact part_jslc
  · apply takeCell
    · decide +kernel
    · exact part_jsld
  · apply takeCell
    · decide +kernel
    · exact part_jsle
  · apply takeCell
    · decide +kernel
    · exact part_jslf
  · apply takeCell
    · decide +kernel
    · exact part_jslg
  · apply takeCell
    · decide +kernel
    · exact part_jslh
  · apply takeCell
    · decide +kernel
    · exact part_jsli
  · apply takeCell
    · decide +kernel
    · exact part_jslj
  · apply takeCell
    · decide +kernel
    · exact part_jslk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jsmd : scan (.fork initial deck) 14 f_jsmd 4 4389 10923 = true := by decide +kernel
theorem part_jsmg : scan (.fork initial deck) 14 f_jsmg 4 7389 10926 = true := by decide +kernel
theorem part_jsmh : scan (.fork initial deck) 14 f_jsmh 4 8389 10927 = true := by decide +kernel
theorem part_jsmi : scan (.fork initial deck) 14 f_jsmi 4 9389 10928 = true := by decide +kernel
theorem part_jsmm : scan (.fork initial deck) 14 f_jsmm 4 13389 10932 = true := by decide +kernel
theorem part_jsm : scan (.fork initial deck) 15 f_jsm 3 1389 1092 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsmd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsmg
  · apply takeCell
    · decide +kernel
    · exact part_jsmh
  · apply takeCell
    · decide +kernel
    · exact part_jsmi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jsng : scan (.fork initial deck) 14 f_jsng 4 7489 10936 = true := by decide +kernel
theorem part_jsnk : scan (.fork initial deck) 14 f_jsnk 4 11489 10940 = true := by decide +kernel
theorem part_jsnl : scan (.fork initial deck) 14 f_jsnl 4 12489 10941 = true := by decide +kernel
theorem part_jsnm : scan (.fork initial deck) 14 f_jsnm 4 13489 10942 = true := by decide +kernel
theorem part_jsnn : scan (.fork initial deck) 14 f_jsnn 4 14489 10943 = true := by decide +kernel
theorem part_jsn : scan (.fork initial deck) 15 f_jsn 3 1489 1093 = true := by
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
    · exact part_jsng
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsnk
  · apply takeCell
    · decide +kernel
    · exact part_jsnl
  · apply takeCell
    · decide +kernel
    · exact part_jsnm
  · apply takeCell
    · decide +kernel
    · exact part_jsnn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jsof : scan (.fork initial deck) 14 f_jsof 4 6589 10945 = true := by decide +kernel
theorem part_jsoj : scan (.fork initial deck) 14 f_jsoj 4 10589 10949 = true := by decide +kernel
theorem part_jsok : scan (.fork initial deck) 14 f_jsok 4 11589 10950 = true := by decide +kernel
theorem part_jsom : scan (.fork initial deck) 14 f_jsom 4 13589 10952 = true := by decide +kernel
theorem part_jsoo : scan (.fork initial deck) 14 f_jsoo 4 15589 10954 = true := by decide +kernel
theorem part_jso : scan (.fork initial deck) 15 f_jso 3 1589 1094 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsof
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsoj
  · apply takeCell
    · decide +kernel
    · exact part_jsok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jsoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jspg : scan (.fork initial deck) 14 f_jspg 4 7689 10956 = true := by decide +kernel
theorem part_jsph : scan (.fork initial deck) 14 f_jsph 4 8689 10957 = true := by decide +kernel
theorem part_jspi : scan (.fork initial deck) 14 f_jspi 4 9689 10958 = true := by decide +kernel
theorem part_jspj : scan (.fork initial deck) 14 f_jspj 4 10689 10959 = true := by decide +kernel
theorem part_jspk : scan (.fork initial deck) 14 f_jspk 4 11689 10960 = true := by decide +kernel
theorem part_jspl : scan (.fork initial deck) 14 f_jspl 4 12689 10961 = true := by decide +kernel
theorem part_jspn : scan (.fork initial deck) 14 f_jspn 4 14689 10963 = true := by decide +kernel
theorem part_jspo : scan (.fork initial deck) 14 f_jspo 4 15689 10964 = true := by decide +kernel
theorem part_jspp : scan (.fork initial deck) 14 f_jspp 4 16689 10965 = true := by decide +kernel
theorem part_jsp : scan (.fork initial deck) 15 f_jsp 3 1689 1095 = true := by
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
    · exact part_jspg
  · apply takeCell
    · decide +kernel
    · exact part_jsph
  · apply takeCell
    · decide +kernel
    · exact part_jspi
  · apply takeCell
    · decide +kernel
    · exact part_jspj
  · apply takeCell
    · decide +kernel
    · exact part_jspk
  · apply takeCell
    · decide +kernel
    · exact part_jspl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_jspn
  · apply takeCell
    · decide +kernel
    · exact part_jspo
  · apply takeCell
    · decide +kernel
    · exact part_jspp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_jsq : scan (.fork initial deck) 15 f_jsq 3 1789 1096 = true := by decide +kernel
theorem part_jsr : scan (.fork initial deck) 15 f_jsr 3 1889 1097 = true := by decide +kernel
theorem part_jss : scan (.fork initial deck) 15 f_jss 3 1989 1098 = true := by decide +kernel
theorem part_js : scan (.fork initial deck) 16 f_js 2 189 108 = true := by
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
    · exact part_jsi
  · apply takeCell
    · decide +kernel
    · exact part_jsj
  · apply takeCell
    · decide +kernel
    · exact part_jsk
  · apply takeCell
    · decide +kernel
    · exact part_jsl
  · apply takeCell
    · decide +kernel
    · exact part_jsm
  · apply takeCell
    · decide +kernel
    · exact part_jsn
  · apply takeCell
    · decide +kernel
    · exact part_jso
  · apply takeCell
    · decide +kernel
    · exact part_jsp
  · apply takeCell
    · decide +kernel
    · exact part_jsq
  · apply takeCell
    · decide +kernel
    · exact part_jsr
  · apply takeCell
    · decide +kernel
    · exact part_jss

theorem part_j : scan (.fork initial deck) 17 f_j 1 9 9 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ja
  · apply takeCell
    · decide +kernel
    · exact part_jb
  · apply takeCell
    · decide +kernel
    · exact part_jc
  · apply takeCell
    · decide +kernel
    · exact part_jd
  · apply takeCell
    · decide +kernel
    · exact part_je
  · apply takeCell
    · decide +kernel
    · exact part_jf
  · apply takeCell
    · decide +kernel
    · exact part_jg
  · apply takeCell
    · decide +kernel
    · exact part_jh
  · apply takeCell
    · decide +kernel
    · exact part_ji
  · apply takeCell
    · decide +kernel
    · exact part_jj
  · apply takeCell
    · decide +kernel
    · exact part_jk
  · apply takeCell
    · decide +kernel
    · exact part_jl
  · apply takeCell
    · decide +kernel
    · exact part_jm
  · apply takeCell
    · decide +kernel
    · exact part_jn
  · apply takeCell
    · decide +kernel
    · exact part_jo
  · apply takeCell
    · decide +kernel
    · exact part_jp
  · apply takeCell
    · decide +kernel
    · exact part_jq
  · apply takeCell
    · decide +kernel
    · exact part_jr
  · apply takeCell
    · decide +kernel
    · exact part_js

end FourPhase.Prefix.Exacts
