import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_iaaa : scan (.fork initial deck) 14 f_iaaa 4 8 8000 = true := by decide +kernel
theorem part_iaab : scan (.fork initial deck) 14 f_iaab 4 1008 8001 = true := by decide +kernel
theorem part_iaac : scan (.fork initial deck) 14 f_iaac 4 2008 8002 = true := by decide +kernel
theorem part_iaai : scan (.fork initial deck) 14 f_iaai 4 8008 8008 = true := by decide +kernel
theorem part_iaaj : scan (.fork initial deck) 14 f_iaaj 4 9008 8009 = true := by decide +kernel
theorem part_iaak : scan (.fork initial deck) 14 f_iaak 4 10008 8010 = true := by decide +kernel
theorem part_iaaq : scan (.fork initial deck) 14 f_iaaq 4 16008 8016 = true := by decide +kernel
theorem part_iaa : scan (.fork initial deck) 15 f_iaa 3 8 800 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iaaa
  · apply takeCell
    · decide +kernel
    · exact part_iaab
  · apply takeCell
    · decide +kernel
    · exact part_iaac
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iaai
  · apply takeCell
    · decide +kernel
    · exact part_iaaj
  · apply takeCell
    · decide +kernel
    · exact part_iaak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iaaq
  · decide +kernel
  · decide +kernel

theorem part_iab : scan (.fork initial deck) 15 f_iab 3 108 801 = true := by decide +kernel
theorem part_iac : scan (.fork initial deck) 15 f_iac 3 208 802 = true := by decide +kernel
theorem part_iad : scan (.fork initial deck) 15 f_iad 3 308 803 = true := by decide +kernel
theorem part_iae : scan (.fork initial deck) 15 f_iae 3 408 804 = true := by decide +kernel
theorem part_iaf : scan (.fork initial deck) 15 f_iaf 3 508 805 = true := by decide +kernel
theorem part_iag : scan (.fork initial deck) 15 f_iag 3 608 806 = true := by decide +kernel
theorem part_iah : scan (.fork initial deck) 15 f_iah 3 708 807 = true := by decide +kernel
theorem part_iai : scan (.fork initial deck) 15 f_iai 3 808 808 = true := by decide +kernel
theorem part_iak : scan (.fork initial deck) 15 f_iak 3 1008 810 = true := by decide +kernel
theorem part_iam : scan (.fork initial deck) 15 f_iam 3 1208 812 = true := by decide +kernel
theorem part_iaqa : scan (.fork initial deck) 14 f_iaqa 4 1608 8160 = true := by decide +kernel
theorem part_iaqe : scan (.fork initial deck) 14 f_iaqe 4 5608 8164 = true := by decide +kernel
theorem part_iaqi : scan (.fork initial deck) 14 f_iaqi 4 9608 8168 = true := by decide +kernel
theorem part_iaqj : scan (.fork initial deck) 14 f_iaqj 4 10608 8169 = true := by decide +kernel
theorem part_iaqq : scan (.fork initial deck) 14 f_iaqq 4 17608 8176 = true := by decide +kernel
theorem part_iaq : scan (.fork initial deck) 15 f_iaq 3 1608 816 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iaqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iaqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iaqi
  · apply takeCell
    · decide +kernel
    · exact part_iaqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iaqq
  · decide +kernel
  · decide +kernel

theorem part_iar : scan (.fork initial deck) 15 f_iar 3 1708 817 = true := by decide +kernel
theorem part_ias : scan (.fork initial deck) 15 f_ias 3 1808 818 = true := by decide +kernel
theorem part_ia : scan (.fork initial deck) 16 f_ia 2 8 80 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iaa
  · apply takeCell
    · decide +kernel
    · exact part_iab
  · apply takeCell
    · decide +kernel
    · exact part_iac
  · apply takeCell
    · decide +kernel
    · exact part_iad
  · apply takeCell
    · decide +kernel
    · exact part_iae
  · apply takeCell
    · decide +kernel
    · exact part_iaf
  · apply takeCell
    · decide +kernel
    · exact part_iag
  · apply takeCell
    · decide +kernel
    · exact part_iah
  · apply takeCell
    · decide +kernel
    · exact part_iai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iaq
  · apply takeCell
    · decide +kernel
    · exact part_iar
  · apply takeCell
    · decide +kernel
    · exact part_ias

theorem part_ibb : scan (.fork initial deck) 15 f_ibb 3 118 811 = true := by decide +kernel
theorem part_ibe : scan (.fork initial deck) 15 f_ibe 3 418 814 = true := by decide +kernel
theorem part_ibfb : scan (.fork initial deck) 14 f_ibfb 4 1518 8151 = true := by decide +kernel
theorem part_ibfd : scan (.fork initial deck) 14 f_ibfd 4 3518 8153 = true := by decide +kernel
theorem part_ibff : scan (.fork initial deck) 14 f_ibff 4 5518 8155 = true := by decide +kernel
theorem part_ibfg : scan (.fork initial deck) 14 f_ibfg 4 6518 8156 = true := by decide +kernel
theorem part_ibfi : scan (.fork initial deck) 14 f_ibfi 4 8518 8158 = true := by decide +kernel
theorem part_ibfj : scan (.fork initial deck) 14 f_ibfj 4 9518 8159 = true := by decide +kernel
theorem part_ibf : scan (.fork initial deck) 15 f_ibf 3 518 815 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibfb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibfd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibff
  · apply takeCell
    · decide +kernel
    · exact part_ibfg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibfi
  · apply takeCell
    · decide +kernel
    · exact part_ibfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ibg : scan (.fork initial deck) 15 f_ibg 3 618 816 = true := by decide +kernel
theorem part_ibh : scan (.fork initial deck) 15 f_ibh 3 718 817 = true := by decide +kernel
theorem part_ibm : scan (.fork initial deck) 15 f_ibm 3 1218 822 = true := by decide +kernel
theorem part_ibn : scan (.fork initial deck) 15 f_ibn 3 1318 823 = true := by decide +kernel
theorem part_ib : scan (.fork initial deck) 16 f_ib 2 18 81 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibe
  · apply takeCell
    · decide +kernel
    · exact part_ibf
  · apply takeCell
    · decide +kernel
    · exact part_ibg
  · apply takeCell
    · decide +kernel
    · exact part_ibh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ibm
  · apply takeCell
    · decide +kernel
    · exact part_ibn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ica : scan (.fork initial deck) 15 f_ica 3 28 820 = true := by decide +kernel
theorem part_icb : scan (.fork initial deck) 15 f_icb 3 128 821 = true := by decide +kernel
theorem part_icc : scan (.fork initial deck) 15 f_icc 3 228 822 = true := by decide +kernel
theorem part_icd : scan (.fork initial deck) 15 f_icd 3 328 823 = true := by decide +kernel
theorem part_ice : scan (.fork initial deck) 15 f_ice 3 428 824 = true := by decide +kernel
theorem part_icg : scan (.fork initial deck) 15 f_icg 3 628 826 = true := by decide +kernel
theorem part_ici : scan (.fork initial deck) 15 f_ici 3 828 828 = true := by decide +kernel
theorem part_ics : scan (.fork initial deck) 15 f_ics 3 1828 838 = true := by decide +kernel
theorem part_ic : scan (.fork initial deck) 16 f_ic 2 28 82 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ica
  · apply takeCell
    · decide +kernel
    · exact part_icb
  · apply takeCell
    · decide +kernel
    · exact part_icc
  · apply takeCell
    · decide +kernel
    · exact part_icd
  · apply takeCell
    · decide +kernel
    · exact part_ice
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_icg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ici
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
    · exact part_ics

theorem part_id : scan (.fork initial deck) 16 f_id 2 38 83 = true := by decide +kernel
theorem part_iea : scan (.fork initial deck) 15 f_iea 3 48 840 = true := by decide +kernel
theorem part_ieb : scan (.fork initial deck) 15 f_ieb 3 148 841 = true := by decide +kernel
theorem part_iec : scan (.fork initial deck) 15 f_iec 3 248 842 = true := by decide +kernel
theorem part_ied : scan (.fork initial deck) 15 f_ied 3 348 843 = true := by decide +kernel
theorem part_ieea : scan (.fork initial deck) 14 f_ieea 4 448 8440 = true := by decide +kernel
theorem part_ieed : scan (.fork initial deck) 14 f_ieed 4 3448 8443 = true := by decide +kernel
theorem part_ieee : scan (.fork initial deck) 14 f_ieee 4 4448 8444 = true := by decide +kernel
theorem part_ieef : scan (.fork initial deck) 14 f_ieef 4 5448 8445 = true := by decide +kernel
theorem part_ieeg : scan (.fork initial deck) 14 f_ieeg 4 6448 8446 = true := by decide +kernel
theorem part_ieeh : scan (.fork initial deck) 14 f_ieeh 4 7448 8447 = true := by decide +kernel
theorem part_ieei : scan (.fork initial deck) 14 f_ieei 4 8448 8448 = true := by decide +kernel
theorem part_iee : scan (.fork initial deck) 15 f_iee 3 448 844 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ieea
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ieed
  · apply takeCell
    · decide +kernel
    · exact part_ieee
  · apply takeCell
    · decide +kernel
    · exact part_ieef
  · apply takeCell
    · decide +kernel
    · exact part_ieeg
  · apply takeCell
    · decide +kernel
    · exact part_ieeh
  · apply takeCell
    · decide +kernel
    · exact part_ieei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ief : scan (.fork initial deck) 15 f_ief 3 548 845 = true := by decide +kernel
theorem part_ieg : scan (.fork initial deck) 15 f_ieg 3 648 846 = true := by decide +kernel
theorem part_ieie : scan (.fork initial deck) 14 f_ieie 4 4848 8484 = true := by decide +kernel
theorem part_ieig : scan (.fork initial deck) 14 f_ieig 4 6848 8486 = true := by decide +kernel
theorem part_ieii : scan (.fork initial deck) 14 f_ieii 4 8848 8488 = true := by decide +kernel
theorem part_ieiq : scan (.fork initial deck) 14 f_ieiq 4 16848 8496 = true := by decide +kernel
theorem part_iei : scan (.fork initial deck) 15 f_iei 3 848 848 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ieie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ieig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ieii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ieiq
  · decide +kernel
  · decide +kernel

theorem part_iej : scan (.fork initial deck) 15 f_iej 3 948 849 = true := by decide +kernel
theorem part_iek : scan (.fork initial deck) 15 f_iek 3 1048 850 = true := by decide +kernel
theorem part_iem : scan (.fork initial deck) 15 f_iem 3 1248 852 = true := by decide +kernel
theorem part_ieq : scan (.fork initial deck) 15 f_ieq 3 1648 856 = true := by decide +kernel
theorem part_ie : scan (.fork initial deck) 16 f_ie 2 48 84 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iea
  · apply takeCell
    · decide +kernel
    · exact part_ieb
  · apply takeCell
    · decide +kernel
    · exact part_iec
  · apply takeCell
    · decide +kernel
    · exact part_ied
  · apply takeCell
    · decide +kernel
    · exact part_iee
  · apply takeCell
    · decide +kernel
    · exact part_ief
  · apply takeCell
    · decide +kernel
    · exact part_ieg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iei
  · apply takeCell
    · decide +kernel
    · exact part_iej
  · apply takeCell
    · decide +kernel
    · exact part_iek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ieq
  · decide +kernel
  · decide +kernel

theorem part_ifa : scan (.fork initial deck) 15 f_ifa 3 58 850 = true := by decide +kernel
theorem part_ifb : scan (.fork initial deck) 15 f_ifb 3 158 851 = true := by decide +kernel
theorem part_iff : scan (.fork initial deck) 15 f_iff 3 558 855 = true := by decide +kernel
theorem part_ifg : scan (.fork initial deck) 15 f_ifg 3 658 856 = true := by decide +kernel
theorem part_ifh : scan (.fork initial deck) 15 f_ifh 3 758 857 = true := by decide +kernel
theorem part_ifi : scan (.fork initial deck) 15 f_ifi 3 858 858 = true := by decide +kernel
theorem part_ifj : scan (.fork initial deck) 15 f_ifj 3 958 859 = true := by decide +kernel
theorem part_ifo : scan (.fork initial deck) 15 f_ifo 3 1458 864 = true := by decide +kernel
theorem part_ifp : scan (.fork initial deck) 15 f_ifp 3 1558 865 = true := by decide +kernel
theorem part_ifqb : scan (.fork initial deck) 14 f_ifqb 4 2658 8661 = true := by decide +kernel
theorem part_ifqc : scan (.fork initial deck) 14 f_ifqc 4 3658 8662 = true := by decide +kernel
theorem part_ifqf : scan (.fork initial deck) 14 f_ifqf 4 6658 8665 = true := by decide +kernel
theorem part_ifqr : scan (.fork initial deck) 14 f_ifqr 4 18658 8677 = true := by decide +kernel
theorem part_ifq : scan (.fork initial deck) 15 f_ifq 3 1658 866 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ifqb
  · apply takeCell
    · decide +kernel
    · exact part_ifqc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ifqf
  · decide +kernel
  · decide +kernel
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
    · exact part_ifqr
  · decide +kernel

theorem part_ifr : scan (.fork initial deck) 15 f_ifr 3 1758 867 = true := by decide +kernel
theorem part_if : scan (.fork initial deck) 16 f_if 2 58 85 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ifa
  · apply takeCell
    · decide +kernel
    · exact part_ifb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iff
  · apply takeCell
    · decide +kernel
    · exact part_ifg
  · apply takeCell
    · decide +kernel
    · exact part_ifh
  · apply takeCell
    · decide +kernel
    · exact part_ifi
  · apply takeCell
    · decide +kernel
    · exact part_ifj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ifo
  · apply takeCell
    · decide +kernel
    · exact part_ifp
  · apply takeCell
    · decide +kernel
    · exact part_ifq
  · apply takeCell
    · decide +kernel
    · exact part_ifr
  · decide +kernel

theorem part_iga : scan (.fork initial deck) 15 f_iga 3 68 860 = true := by decide +kernel
theorem part_igb : scan (.fork initial deck) 15 f_igb 3 168 861 = true := by decide +kernel
theorem part_igc : scan (.fork initial deck) 15 f_igc 3 268 862 = true := by decide +kernel
theorem part_igd : scan (.fork initial deck) 15 f_igd 3 368 863 = true := by decide +kernel
theorem part_igei : scan (.fork initial deck) 14 f_igei 4 8468 8648 = true := by decide +kernel
theorem part_igek : scan (.fork initial deck) 14 f_igek 4 10468 8650 = true := by decide +kernel
theorem part_igem : scan (.fork initial deck) 14 f_igem 4 12468 8652 = true := by decide +kernel
theorem part_igeo : scan (.fork initial deck) 14 f_igeo 4 14468 8654 = true := by decide +kernel
theorem part_igeq : scan (.fork initial deck) 14 f_igeq 4 16468 8656 = true := by decide +kernel
theorem part_iges : scan (.fork initial deck) 14 f_iges 4 18468 8658 = true := by decide +kernel
theorem part_ige : scan (.fork initial deck) 15 f_ige 3 468 864 = true := by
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
    · exact part_igei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igeq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iges

theorem part_igf : scan (.fork initial deck) 15 f_igf 3 568 865 = true := by decide +kernel
theorem part_igg : scan (.fork initial deck) 15 f_igg 3 668 866 = true := by decide +kernel
theorem part_igi : scan (.fork initial deck) 15 f_igi 3 868 868 = true := by decide +kernel
theorem part_igj : scan (.fork initial deck) 15 f_igj 3 968 869 = true := by decide +kernel
theorem part_igk : scan (.fork initial deck) 15 f_igk 3 1068 870 = true := by decide +kernel
theorem part_igm : scan (.fork initial deck) 15 f_igm 3 1268 872 = true := by decide +kernel
theorem part_ignd : scan (.fork initial deck) 14 f_ignd 4 4368 8733 = true := by decide +kernel
theorem part_igne : scan (.fork initial deck) 14 f_igne 4 5368 8734 = true := by decide +kernel
theorem part_ignj : scan (.fork initial deck) 14 f_ignj 4 10368 8739 = true := by decide +kernel
theorem part_ignl : scan (.fork initial deck) 14 f_ignl 4 12368 8741 = true := by decide +kernel
theorem part_ignp : scan (.fork initial deck) 14 f_ignp 4 16368 8745 = true := by decide +kernel
theorem part_ign : scan (.fork initial deck) 15 f_ign 3 1368 873 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ignd
  · apply takeCell
    · decide +kernel
    · exact part_igne
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ignj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ignl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ignp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_igo : scan (.fork initial deck) 15 f_igo 3 1468 874 = true := by decide +kernel
theorem part_igr : scan (.fork initial deck) 15 f_igr 3 1768 877 = true := by decide +kernel
theorem part_igsa : scan (.fork initial deck) 14 f_igsa 4 1868 8780 = true := by decide +kernel
theorem part_igsc : scan (.fork initial deck) 14 f_igsc 4 3868 8782 = true := by decide +kernel
theorem part_igse : scan (.fork initial deck) 14 f_igse 4 5868 8784 = true := by decide +kernel
theorem part_igsg : scan (.fork initial deck) 14 f_igsg 4 7868 8786 = true := by decide +kernel
theorem part_igsi : scan (.fork initial deck) 14 f_igsi 4 9868 8788 = true := by decide +kernel
theorem part_igsj : scan (.fork initial deck) 14 f_igsj 4 10868 8789 = true := by decide +kernel
theorem part_igsk : scan (.fork initial deck) 14 f_igsk 4 11868 8790 = true := by decide +kernel
theorem part_igsm : scan (.fork initial deck) 14 f_igsm 4 13868 8792 = true := by decide +kernel
theorem part_igso : scan (.fork initial deck) 14 f_igso 4 15868 8794 = true := by decide +kernel
theorem part_igs : scan (.fork initial deck) 15 f_igs 3 1868 878 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_igsa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igsc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igse
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igsg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igsi
  · apply takeCell
    · decide +kernel
    · exact part_igsj
  · apply takeCell
    · decide +kernel
    · exact part_igsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ig : scan (.fork initial deck) 16 f_ig 2 68 86 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iga
  · apply takeCell
    · decide +kernel
    · exact part_igb
  · apply takeCell
    · decide +kernel
    · exact part_igc
  · apply takeCell
    · decide +kernel
    · exact part_igd
  · apply takeCell
    · decide +kernel
    · exact part_ige
  · apply takeCell
    · decide +kernel
    · exact part_igf
  · apply takeCell
    · decide +kernel
    · exact part_igg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igi
  · apply takeCell
    · decide +kernel
    · exact part_igj
  · apply takeCell
    · decide +kernel
    · exact part_igk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igm
  · apply takeCell
    · decide +kernel
    · exact part_ign
  · apply takeCell
    · decide +kernel
    · exact part_igo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_igr
  · apply takeCell
    · decide +kernel
    · exact part_igs

theorem part_iha : scan (.fork initial deck) 15 f_iha 3 78 870 = true := by decide +kernel
theorem part_ihb : scan (.fork initial deck) 15 f_ihb 3 178 871 = true := by decide +kernel
theorem part_ihc : scan (.fork initial deck) 15 f_ihc 3 278 872 = true := by decide +kernel
theorem part_ihd : scan (.fork initial deck) 15 f_ihd 3 378 873 = true := by decide +kernel
theorem part_ihe : scan (.fork initial deck) 15 f_ihe 3 478 874 = true := by decide +kernel
theorem part_ihf : scan (.fork initial deck) 15 f_ihf 3 578 875 = true := by decide +kernel
theorem part_ihg : scan (.fork initial deck) 15 f_ihg 3 678 876 = true := by decide +kernel
theorem part_ihh : scan (.fork initial deck) 15 f_ihh 3 778 877 = true := by decide +kernel
theorem part_ihi : scan (.fork initial deck) 15 f_ihi 3 878 878 = true := by decide +kernel
theorem part_ihj : scan (.fork initial deck) 15 f_ihj 3 978 879 = true := by decide +kernel
theorem part_ihk : scan (.fork initial deck) 15 f_ihk 3 1078 880 = true := by decide +kernel
theorem part_ihl : scan (.fork initial deck) 15 f_ihl 3 1178 881 = true := by decide +kernel
theorem part_ihm : scan (.fork initial deck) 15 f_ihm 3 1278 882 = true := by decide +kernel
theorem part_ihn : scan (.fork initial deck) 15 f_ihn 3 1378 883 = true := by decide +kernel
theorem part_ihp : scan (.fork initial deck) 15 f_ihp 3 1578 885 = true := by decide +kernel
theorem part_ihqh : scan (.fork initial deck) 14 f_ihqh 4 8678 8867 = true := by decide +kernel
theorem part_ihqi : scan (.fork initial deck) 14 f_ihqi 4 9678 8868 = true := by decide +kernel
theorem part_ihql : scan (.fork initial deck) 14 f_ihql 4 12678 8871 = true := by decide +kernel
theorem part_ihqmh : scan (.fork initial deck) 13 f_ihqmh 5 83678 88727 = true := by decide +kernel
theorem part_ihqm : scan (.fork initial deck) 14 f_ihqm 4 13678 8872 = true := by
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
    · exact part_ihqmh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ihqo : scan (.fork initial deck) 14 f_ihqo 4 15678 8874 = true := by decide +kernel
theorem part_ihq : scan (.fork initial deck) 15 f_ihq 3 1678 886 = true := by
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
    · exact part_ihqh
  · apply takeCell
    · decide +kernel
    · exact part_ihqi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ihql
  · apply takeCell
    · decide +kernel
    · exact part_ihqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ihqo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ihrf : scan (.fork initial deck) 14 f_ihrf 4 6778 8875 = true := by decide +kernel
theorem part_ihro : scan (.fork initial deck) 14 f_ihro 4 15778 8884 = true := by decide +kernel
theorem part_ihrp : scan (.fork initial deck) 14 f_ihrp 4 16778 8885 = true := by decide +kernel
theorem part_ihrr : scan (.fork initial deck) 14 f_ihrr 4 18778 8887 = true := by decide +kernel
theorem part_ihr : scan (.fork initial deck) 15 f_ihr 3 1778 887 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ihrf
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
    · exact part_ihro
  · apply takeCell
    · decide +kernel
    · exact part_ihrp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ihrr
  · decide +kernel

theorem part_ihsk : scan (.fork initial deck) 14 f_ihsk 4 11878 8890 = true := by decide +kernel
theorem part_ihsm : scan (.fork initial deck) 14 f_ihsm 4 13878 8892 = true := by decide +kernel
theorem part_ihsn : scan (.fork initial deck) 14 f_ihsn 4 14878 8893 = true := by decide +kernel
theorem part_ihso : scan (.fork initial deck) 14 f_ihso 4 15878 8894 = true := by decide +kernel
theorem part_ihs : scan (.fork initial deck) 15 f_ihs 3 1878 888 = true := by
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
    · exact part_ihsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ihsm
  · apply takeCell
    · decide +kernel
    · exact part_ihsn
  · apply takeCell
    · decide +kernel
    · exact part_ihso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ih : scan (.fork initial deck) 16 f_ih 2 78 87 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iha
  · apply takeCell
    · decide +kernel
    · exact part_ihb
  · apply takeCell
    · decide +kernel
    · exact part_ihc
  · apply takeCell
    · decide +kernel
    · exact part_ihd
  · apply takeCell
    · decide +kernel
    · exact part_ihe
  · apply takeCell
    · decide +kernel
    · exact part_ihf
  · apply takeCell
    · decide +kernel
    · exact part_ihg
  · apply takeCell
    · decide +kernel
    · exact part_ihh
  · apply takeCell
    · decide +kernel
    · exact part_ihi
  · apply takeCell
    · decide +kernel
    · exact part_ihj
  · apply takeCell
    · decide +kernel
    · exact part_ihk
  · apply takeCell
    · decide +kernel
    · exact part_ihl
  · apply takeCell
    · decide +kernel
    · exact part_ihm
  · apply takeCell
    · decide +kernel
    · exact part_ihn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ihp
  · apply takeCell
    · decide +kernel
    · exact part_ihq
  · apply takeCell
    · decide +kernel
    · exact part_ihr
  · apply takeCell
    · decide +kernel
    · exact part_ihs

theorem part_iiaa : scan (.fork initial deck) 14 f_iiaa 4 88 8800 = true := by decide +kernel
theorem part_iiab : scan (.fork initial deck) 14 f_iiab 4 1088 8801 = true := by decide +kernel
theorem part_iiac : scan (.fork initial deck) 14 f_iiac 4 2088 8802 = true := by decide +kernel
theorem part_iiad : scan (.fork initial deck) 14 f_iiad 4 3088 8803 = true := by decide +kernel
theorem part_iiae : scan (.fork initial deck) 14 f_iiae 4 4088 8804 = true := by decide +kernel
theorem part_iiaf : scan (.fork initial deck) 14 f_iiaf 4 5088 8805 = true := by decide +kernel
theorem part_iiag : scan (.fork initial deck) 14 f_iiag 4 6088 8806 = true := by decide +kernel
theorem part_iiah : scan (.fork initial deck) 14 f_iiah 4 7088 8807 = true := by decide +kernel
theorem part_iiaia : scan (.fork initial deck) 13 f_iiaia 5 8088 88080 = true := by decide +kernel
theorem part_iiaii : scan (.fork initial deck) 13 f_iiaii 5 88088 88088 = true := by decide +kernel
theorem part_iiaij : scan (.fork initial deck) 13 f_iiaij 5 98088 88089 = true := by decide +kernel
theorem part_iiaim : scan (.fork initial deck) 13 f_iiaim 5 128088 88092 = true := by decide +kernel
theorem part_iiaio : scan (.fork initial deck) 13 f_iiaio 5 148088 88094 = true := by decide +kernel
theorem part_iiaiq : scan (.fork initial deck) 13 f_iiaiq 5 168088 88096 = true := by decide +kernel
theorem part_iiai : scan (.fork initial deck) 14 f_iiai 4 8088 8808 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiaia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiaii
  · apply takeCell
    · decide +kernel
    · exact part_iiaij
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiaim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiaio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiaiq
  · decide +kernel
  · decide +kernel

theorem part_iiaj : scan (.fork initial deck) 14 f_iiaj 4 9088 8809 = true := by decide +kernel
theorem part_iiak : scan (.fork initial deck) 14 f_iiak 4 10088 8810 = true := by decide +kernel
theorem part_iiam : scan (.fork initial deck) 14 f_iiam 4 12088 8812 = true := by decide +kernel
theorem part_iiao : scan (.fork initial deck) 14 f_iiao 4 14088 8814 = true := by decide +kernel
theorem part_iiaq : scan (.fork initial deck) 14 f_iiaq 4 16088 8816 = true := by decide +kernel
theorem part_iiar : scan (.fork initial deck) 14 f_iiar 4 17088 8817 = true := by decide +kernel
theorem part_iias : scan (.fork initial deck) 14 f_iias 4 18088 8818 = true := by decide +kernel
theorem part_iia : scan (.fork initial deck) 15 f_iia 3 88 880 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiaa
  · apply takeCell
    · decide +kernel
    · exact part_iiab
  · apply takeCell
    · decide +kernel
    · exact part_iiac
  · apply takeCell
    · decide +kernel
    · exact part_iiad
  · apply takeCell
    · decide +kernel
    · exact part_iiae
  · apply takeCell
    · decide +kernel
    · exact part_iiaf
  · apply takeCell
    · decide +kernel
    · exact part_iiag
  · apply takeCell
    · decide +kernel
    · exact part_iiah
  · apply takeCell
    · decide +kernel
    · exact part_iiai
  · apply takeCell
    · decide +kernel
    · exact part_iiaj
  · apply takeCell
    · decide +kernel
    · exact part_iiak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiaq
  · apply takeCell
    · decide +kernel
    · exact part_iiar
  · apply takeCell
    · decide +kernel
    · exact part_iias

theorem part_iiba : scan (.fork initial deck) 14 f_iiba 4 188 8810 = true := by decide +kernel
theorem part_iibb : scan (.fork initial deck) 14 f_iibb 4 1188 8811 = true := by decide +kernel
theorem part_iibc : scan (.fork initial deck) 14 f_iibc 4 2188 8812 = true := by decide +kernel
theorem part_iibd : scan (.fork initial deck) 14 f_iibd 4 3188 8813 = true := by decide +kernel
theorem part_iibe : scan (.fork initial deck) 14 f_iibe 4 4188 8814 = true := by decide +kernel
theorem part_iibf : scan (.fork initial deck) 14 f_iibf 4 5188 8815 = true := by decide +kernel
theorem part_iibg : scan (.fork initial deck) 14 f_iibg 4 6188 8816 = true := by decide +kernel
theorem part_iibi : scan (.fork initial deck) 14 f_iibi 4 8188 8818 = true := by decide +kernel
theorem part_iibj : scan (.fork initial deck) 14 f_iibj 4 9188 8819 = true := by decide +kernel
theorem part_iibk : scan (.fork initial deck) 14 f_iibk 4 10188 8820 = true := by decide +kernel
theorem part_iibn : scan (.fork initial deck) 14 f_iibn 4 13188 8823 = true := by decide +kernel
theorem part_iibo : scan (.fork initial deck) 14 f_iibo 4 14188 8824 = true := by decide +kernel
theorem part_iibp : scan (.fork initial deck) 14 f_iibp 4 15188 8825 = true := by decide +kernel
theorem part_iib : scan (.fork initial deck) 15 f_iib 3 188 881 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiba
  · apply takeCell
    · decide +kernel
    · exact part_iibb
  · apply takeCell
    · decide +kernel
    · exact part_iibc
  · apply takeCell
    · decide +kernel
    · exact part_iibd
  · apply takeCell
    · decide +kernel
    · exact part_iibe
  · apply takeCell
    · decide +kernel
    · exact part_iibf
  · apply takeCell
    · decide +kernel
    · exact part_iibg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iibi
  · apply takeCell
    · decide +kernel
    · exact part_iibj
  · apply takeCell
    · decide +kernel
    · exact part_iibk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iibn
  · apply takeCell
    · decide +kernel
    · exact part_iibo
  · apply takeCell
    · decide +kernel
    · exact part_iibp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iicc : scan (.fork initial deck) 14 f_iicc 4 2288 8822 = true := by decide +kernel
theorem part_iicec : scan (.fork initial deck) 13 f_iicec 5 24288 88242 = true := by decide +kernel
theorem part_iicee : scan (.fork initial deck) 13 f_iicee 5 44288 88244 = true := by decide +kernel
theorem part_iicej : scan (.fork initial deck) 13 f_iicej 5 94288 88249 = true := by decide +kernel
theorem part_iiceo : scan (.fork initial deck) 13 f_iiceo 5 144288 88254 = true := by decide +kernel
theorem part_iicer : scan (.fork initial deck) 13 f_iicer 5 174288 88257 = true := by decide +kernel
theorem part_iice : scan (.fork initial deck) 14 f_iice 4 4288 8824 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiceo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicer
  · decide +kernel

theorem part_iicf : scan (.fork initial deck) 14 f_iicf 4 5288 8825 = true := by decide +kernel
theorem part_iicg : scan (.fork initial deck) 14 f_iicg 4 6288 8826 = true := by decide +kernel
theorem part_iick : scan (.fork initial deck) 14 f_iick 4 10288 8830 = true := by decide +kernel
theorem part_iicm : scan (.fork initial deck) 14 f_iicm 4 12288 8832 = true := by decide +kernel
theorem part_iicn : scan (.fork initial deck) 14 f_iicn 4 13288 8833 = true := by decide +kernel
theorem part_iico : scan (.fork initial deck) 14 f_iico 4 14288 8834 = true := by decide +kernel
theorem part_iicq : scan (.fork initial deck) 14 f_iicq 4 16288 8836 = true := by decide +kernel
theorem part_iicr : scan (.fork initial deck) 14 f_iicr 4 17288 8837 = true := by decide +kernel
theorem part_iics : scan (.fork initial deck) 14 f_iics 4 18288 8838 = true := by decide +kernel
theorem part_iic : scan (.fork initial deck) 15 f_iic 3 288 882 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iice
  · apply takeCell
    · decide +kernel
    · exact part_iicf
  · apply takeCell
    · decide +kernel
    · exact part_iicg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iick
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicm
  · apply takeCell
    · decide +kernel
    · exact part_iicn
  · apply takeCell
    · decide +kernel
    · exact part_iico
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iicq
  · apply takeCell
    · decide +kernel
    · exact part_iicr
  · apply takeCell
    · decide +kernel
    · exact part_iics

theorem part_iide : scan (.fork initial deck) 14 f_iide 4 4388 8834 = true := by decide +kernel
theorem part_iidf : scan (.fork initial deck) 14 f_iidf 4 5388 8835 = true := by decide +kernel
theorem part_iidg : scan (.fork initial deck) 14 f_iidg 4 6388 8836 = true := by decide +kernel
theorem part_iidi : scan (.fork initial deck) 14 f_iidi 4 8388 8838 = true := by decide +kernel
theorem part_iidj : scan (.fork initial deck) 14 f_iidj 4 9388 8839 = true := by decide +kernel
theorem part_iidm : scan (.fork initial deck) 14 f_iidm 4 12388 8842 = true := by decide +kernel
theorem part_iid : scan (.fork initial deck) 15 f_iid 3 388 883 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iide
  · apply takeCell
    · decide +kernel
    · exact part_iidf
  · apply takeCell
    · decide +kernel
    · exact part_iidg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iidi
  · apply takeCell
    · decide +kernel
    · exact part_iidj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iidm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iiea : scan (.fork initial deck) 14 f_iiea 4 488 8840 = true := by decide +kernel
theorem part_iieb : scan (.fork initial deck) 14 f_iieb 4 1488 8841 = true := by decide +kernel
theorem part_iiec : scan (.fork initial deck) 14 f_iiec 4 2488 8842 = true := by decide +kernel
theorem part_iied : scan (.fork initial deck) 14 f_iied 4 3488 8843 = true := by decide +kernel
theorem part_iiee : scan (.fork initial deck) 14 f_iiee 4 4488 8844 = true := by decide +kernel
theorem part_iief : scan (.fork initial deck) 14 f_iief 4 5488 8845 = true := by decide +kernel
theorem part_iieg : scan (.fork initial deck) 14 f_iieg 4 6488 8846 = true := by decide +kernel
theorem part_iieh : scan (.fork initial deck) 14 f_iieh 4 7488 8847 = true := by decide +kernel
theorem part_iiei : scan (.fork initial deck) 14 f_iiei 4 8488 8848 = true := by decide +kernel
theorem part_iiej : scan (.fork initial deck) 14 f_iiej 4 9488 8849 = true := by decide +kernel
theorem part_iiel : scan (.fork initial deck) 14 f_iiel 4 11488 8851 = true := by decide +kernel
theorem part_iiem : scan (.fork initial deck) 14 f_iiem 4 12488 8852 = true := by decide +kernel
theorem part_iieo : scan (.fork initial deck) 14 f_iieo 4 14488 8854 = true := by decide +kernel
theorem part_iieq : scan (.fork initial deck) 14 f_iieq 4 16488 8856 = true := by decide +kernel
theorem part_iie : scan (.fork initial deck) 15 f_iie 3 488 884 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiea
  · apply takeCell
    · decide +kernel
    · exact part_iieb
  · apply takeCell
    · decide +kernel
    · exact part_iiec
  · apply takeCell
    · decide +kernel
    · exact part_iied
  · apply takeCell
    · decide +kernel
    · exact part_iiee
  · apply takeCell
    · decide +kernel
    · exact part_iief
  · apply takeCell
    · decide +kernel
    · exact part_iieg
  · apply takeCell
    · decide +kernel
    · exact part_iieh
  · apply takeCell
    · decide +kernel
    · exact part_iiei
  · apply takeCell
    · decide +kernel
    · exact part_iiej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiel
  · apply takeCell
    · decide +kernel
    · exact part_iiem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iieo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iieq
  · decide +kernel
  · decide +kernel

theorem part_iifb : scan (.fork initial deck) 14 f_iifb 4 1588 8851 = true := by decide +kernel
theorem part_iife : scan (.fork initial deck) 14 f_iife 4 4588 8854 = true := by decide +kernel
theorem part_iiff : scan (.fork initial deck) 14 f_iiff 4 5588 8855 = true := by decide +kernel
theorem part_iifg : scan (.fork initial deck) 14 f_iifg 4 6588 8856 = true := by decide +kernel
theorem part_iifh : scan (.fork initial deck) 14 f_iifh 4 7588 8857 = true := by decide +kernel
theorem part_iifi : scan (.fork initial deck) 14 f_iifi 4 8588 8858 = true := by decide +kernel
theorem part_iifj : scan (.fork initial deck) 14 f_iifj 4 9588 8859 = true := by decide +kernel
theorem part_iifk : scan (.fork initial deck) 14 f_iifk 4 10588 8860 = true := by decide +kernel
theorem part_iifn : scan (.fork initial deck) 14 f_iifn 4 13588 8863 = true := by decide +kernel
theorem part_iifo : scan (.fork initial deck) 14 f_iifo 4 14588 8864 = true := by decide +kernel
theorem part_iifp : scan (.fork initial deck) 14 f_iifp 4 15588 8865 = true := by decide +kernel
theorem part_iif : scan (.fork initial deck) 15 f_iif 3 588 885 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iifb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iife
  · apply takeCell
    · decide +kernel
    · exact part_iiff
  · apply takeCell
    · decide +kernel
    · exact part_iifg
  · apply takeCell
    · decide +kernel
    · exact part_iifh
  · apply takeCell
    · decide +kernel
    · exact part_iifi
  · apply takeCell
    · decide +kernel
    · exact part_iifj
  · apply takeCell
    · decide +kernel
    · exact part_iifk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iifn
  · apply takeCell
    · decide +kernel
    · exact part_iifo
  · apply takeCell
    · decide +kernel
    · exact part_iifp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iigf : scan (.fork initial deck) 14 f_iigf 4 5688 8865 = true := by decide +kernel
theorem part_iigg : scan (.fork initial deck) 14 f_iigg 4 6688 8866 = true := by decide +kernel
theorem part_iigh : scan (.fork initial deck) 14 f_iigh 4 7688 8867 = true := by decide +kernel
theorem part_iigi : scan (.fork initial deck) 14 f_iigi 4 8688 8868 = true := by decide +kernel
theorem part_iigk : scan (.fork initial deck) 14 f_iigk 4 10688 8870 = true := by decide +kernel
theorem part_iigl : scan (.fork initial deck) 14 f_iigl 4 11688 8871 = true := by decide +kernel
theorem part_iigq : scan (.fork initial deck) 14 f_iigq 4 16688 8876 = true := by decide +kernel
theorem part_iig : scan (.fork initial deck) 15 f_iig 3 688 886 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iigf
  · apply takeCell
    · decide +kernel
    · exact part_iigg
  · apply takeCell
    · decide +kernel
    · exact part_iigh
  · apply takeCell
    · decide +kernel
    · exact part_iigi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iigk
  · apply takeCell
    · decide +kernel
    · exact part_iigl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iigq
  · decide +kernel
  · decide +kernel

theorem part_iih : scan (.fork initial deck) 15 f_iih 3 788 887 = true := by decide +kernel
theorem part_iiia : scan (.fork initial deck) 14 f_iiia 4 888 8880 = true := by decide +kernel
theorem part_iiig : scan (.fork initial deck) 14 f_iiig 4 6888 8886 = true := by decide +kernel
theorem part_iiiia : scan (.fork initial deck) 13 f_iiiia 5 8888 88880 = true := by decide +kernel
theorem part_iiiic : scan (.fork initial deck) 13 f_iiiic 5 28888 88882 = true := by decide +kernel
theorem part_iiiii : scan (.fork initial deck) 13 f_iiiii 5 88888 88888 = true := by decide +kernel
theorem part_iiiij : scan (.fork initial deck) 13 f_iiiij 5 98888 88889 = true := by decide +kernel
theorem part_iiii : scan (.fork initial deck) 14 f_iiii 4 8888 8888 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiiia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiiic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiiii
  · apply takeCell
    · decide +kernel
    · exact part_iiiij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iiij : scan (.fork initial deck) 14 f_iiij 4 9888 8889 = true := by decide +kernel
theorem part_iiik : scan (.fork initial deck) 14 f_iiik 4 10888 8890 = true := by decide +kernel
theorem part_iiil : scan (.fork initial deck) 14 f_iiil 4 11888 8891 = true := by decide +kernel
theorem part_iiim : scan (.fork initial deck) 14 f_iiim 4 12888 8892 = true := by decide +kernel
theorem part_iiin : scan (.fork initial deck) 14 f_iiin 4 13888 8893 = true := by decide +kernel
theorem part_iiip : scan (.fork initial deck) 14 f_iiip 4 15888 8895 = true := by decide +kernel
theorem part_iiiqa : scan (.fork initial deck) 13 f_iiiqa 5 16888 88960 = true := by decide +kernel
theorem part_iiiqi : scan (.fork initial deck) 13 f_iiiqi 5 96888 88968 = true := by decide +kernel
theorem part_iiiqm : scan (.fork initial deck) 13 f_iiiqm 5 136888 88972 = true := by decide +kernel
theorem part_iiiqq : scan (.fork initial deck) 13 f_iiiqq 5 176888 88976 = true := by decide +kernel
theorem part_iiiq : scan (.fork initial deck) 14 f_iiiq 4 16888 8896 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiiqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiiqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiiqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiiqq
  · decide +kernel
  · decide +kernel

theorem part_iiir : scan (.fork initial deck) 14 f_iiir 4 17888 8897 = true := by decide +kernel
theorem part_iiis : scan (.fork initial deck) 14 f_iiis 4 18888 8898 = true := by decide +kernel
theorem part_iii : scan (.fork initial deck) 15 f_iii 3 888 888 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiii
  · apply takeCell
    · decide +kernel
    · exact part_iiij
  · apply takeCell
    · decide +kernel
    · exact part_iiik
  · apply takeCell
    · decide +kernel
    · exact part_iiil
  · apply takeCell
    · decide +kernel
    · exact part_iiim
  · apply takeCell
    · decide +kernel
    · exact part_iiin
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiip
  · apply takeCell
    · decide +kernel
    · exact part_iiiq
  · apply takeCell
    · decide +kernel
    · exact part_iiir
  · apply takeCell
    · decide +kernel
    · exact part_iiis

theorem part_iija : scan (.fork initial deck) 14 f_iija 4 988 8890 = true := by decide +kernel
theorem part_iijb : scan (.fork initial deck) 14 f_iijb 4 1988 8891 = true := by decide +kernel
theorem part_iijd : scan (.fork initial deck) 14 f_iijd 4 3988 8893 = true := by decide +kernel
theorem part_iije : scan (.fork initial deck) 14 f_iije 4 4988 8894 = true := by decide +kernel
theorem part_iijf : scan (.fork initial deck) 14 f_iijf 4 5988 8895 = true := by decide +kernel
theorem part_iijg : scan (.fork initial deck) 14 f_iijg 4 6988 8896 = true := by decide +kernel
theorem part_iijh : scan (.fork initial deck) 14 f_iijh 4 7988 8897 = true := by decide +kernel
theorem part_iijj : scan (.fork initial deck) 14 f_iijj 4 9988 8899 = true := by decide +kernel
theorem part_iijk : scan (.fork initial deck) 14 f_iijk 4 10988 8900 = true := by decide +kernel
theorem part_iijl : scan (.fork initial deck) 14 f_iijl 4 11988 8901 = true := by decide +kernel
theorem part_iijn : scan (.fork initial deck) 14 f_iijn 4 13988 8903 = true := by decide +kernel
theorem part_iijo : scan (.fork initial deck) 14 f_iijo 4 14988 8904 = true := by decide +kernel
theorem part_iijq : scan (.fork initial deck) 14 f_iijq 4 16988 8906 = true := by decide +kernel
theorem part_iijr : scan (.fork initial deck) 14 f_iijr 4 17988 8907 = true := by decide +kernel
theorem part_iijs : scan (.fork initial deck) 14 f_iijs 4 18988 8908 = true := by decide +kernel
theorem part_iij : scan (.fork initial deck) 15 f_iij 3 988 889 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iija
  · apply takeCell
    · decide +kernel
    · exact part_iijb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iijd
  · apply takeCell
    · decide +kernel
    · exact part_iije
  · apply takeCell
    · decide +kernel
    · exact part_iijf
  · apply takeCell
    · decide +kernel
    · exact part_iijg
  · apply takeCell
    · decide +kernel
    · exact part_iijh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iijj
  · apply takeCell
    · decide +kernel
    · exact part_iijk
  · apply takeCell
    · decide +kernel
    · exact part_iijl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iijn
  · apply takeCell
    · decide +kernel
    · exact part_iijo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iijq
  · apply takeCell
    · decide +kernel
    · exact part_iijr
  · apply takeCell
    · decide +kernel
    · exact part_iijs

theorem part_iikc : scan (.fork initial deck) 14 f_iikc 4 3088 8902 = true := by decide +kernel
theorem part_iikd : scan (.fork initial deck) 14 f_iikd 4 4088 8903 = true := by decide +kernel
theorem part_iikg : scan (.fork initial deck) 14 f_iikg 4 7088 8906 = true := by decide +kernel
theorem part_iiki : scan (.fork initial deck) 14 f_iiki 4 9088 8908 = true := by decide +kernel
theorem part_iikm : scan (.fork initial deck) 14 f_iikm 4 13088 8912 = true := by decide +kernel
theorem part_iiko : scan (.fork initial deck) 14 f_iiko 4 15088 8914 = true := by decide +kernel
theorem part_iikq : scan (.fork initial deck) 14 f_iikq 4 17088 8916 = true := by decide +kernel
theorem part_iiks : scan (.fork initial deck) 14 f_iiks 4 19088 8918 = true := by decide +kernel
theorem part_iik : scan (.fork initial deck) 15 f_iik 3 1088 890 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iikc
  · apply takeCell
    · decide +kernel
    · exact part_iikd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iikg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiki
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iikm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iikq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiks

theorem part_iila : scan (.fork initial deck) 14 f_iila 4 1188 8910 = true := by decide +kernel
theorem part_iilb : scan (.fork initial deck) 14 f_iilb 4 2188 8911 = true := by decide +kernel
theorem part_iild : scan (.fork initial deck) 14 f_iild 4 4188 8913 = true := by decide +kernel
theorem part_iilh : scan (.fork initial deck) 14 f_iilh 4 8188 8917 = true := by decide +kernel
theorem part_iilj : scan (.fork initial deck) 14 f_iilj 4 10188 8919 = true := by decide +kernel
theorem part_iilp : scan (.fork initial deck) 14 f_iilp 4 16188 8925 = true := by decide +kernel
theorem part_iil : scan (.fork initial deck) 15 f_iil 3 1188 891 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iila
  · apply takeCell
    · decide +kernel
    · exact part_iilb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iild
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iilh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iilj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iilp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iim : scan (.fork initial deck) 15 f_iim 3 1288 892 = true := by decide +kernel
theorem part_iina : scan (.fork initial deck) 14 f_iina 4 1388 8930 = true := by decide +kernel
theorem part_iinb : scan (.fork initial deck) 14 f_iinb 4 2388 8931 = true := by decide +kernel
theorem part_iinc : scan (.fork initial deck) 14 f_iinc 4 3388 8932 = true := by decide +kernel
theorem part_iine : scan (.fork initial deck) 14 f_iine 4 5388 8934 = true := by decide +kernel
theorem part_iinf : scan (.fork initial deck) 14 f_iinf 4 6388 8935 = true := by decide +kernel
theorem part_iinh : scan (.fork initial deck) 14 f_iinh 4 8388 8937 = true := by decide +kernel
theorem part_iini : scan (.fork initial deck) 14 f_iini 4 9388 8938 = true := by decide +kernel
theorem part_iinj : scan (.fork initial deck) 14 f_iinj 4 10388 8939 = true := by decide +kernel
theorem part_iinl : scan (.fork initial deck) 14 f_iinl 4 12388 8941 = true := by decide +kernel
theorem part_iinr : scan (.fork initial deck) 14 f_iinr 4 18388 8947 = true := by decide +kernel
theorem part_iin : scan (.fork initial deck) 15 f_iin 3 1388 893 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iina
  · apply takeCell
    · decide +kernel
    · exact part_iinb
  · apply takeCell
    · decide +kernel
    · exact part_iinc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iine
  · apply takeCell
    · decide +kernel
    · exact part_iinf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iinh
  · apply takeCell
    · decide +kernel
    · exact part_iini
  · apply takeCell
    · decide +kernel
    · exact part_iinj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iinl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iinr
  · decide +kernel

theorem part_iioa : scan (.fork initial deck) 14 f_iioa 4 1488 8940 = true := by decide +kernel
theorem part_iioc : scan (.fork initial deck) 14 f_iioc 4 3488 8942 = true := by decide +kernel
theorem part_iioh : scan (.fork initial deck) 14 f_iioh 4 8488 8947 = true := by decide +kernel
theorem part_iioo : scan (.fork initial deck) 14 f_iioo 4 15488 8954 = true := by decide +kernel
theorem part_iioq : scan (.fork initial deck) 14 f_iioq 4 17488 8956 = true := by decide +kernel
theorem part_iios : scan (.fork initial deck) 14 f_iios 4 19488 8958 = true := by decide +kernel
theorem part_iio : scan (.fork initial deck) 15 f_iio 3 1488 894 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iioa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iioc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iioh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iioo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iioq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iios

theorem part_iipaob : scan (.fork initial deck) 12 f_iipaob 6 241588 895141 = true := by decide +kernel
theorem part_iipaog : scan (.fork initial deck) 12 f_iipaog 6 741588 895146 = true := by decide +kernel
theorem part_iipao : scan (.fork initial deck) 13 f_iipao 5 141588 89514 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iipaob
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iipaog
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iipa : scan (.fork initial deck) 14 f_iipa 4 1588 8950 = true := by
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
    · exact part_iipao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iipb : scan (.fork initial deck) 14 f_iipb 4 2588 8951 = true := by decide +kernel
theorem part_iipc : scan (.fork initial deck) 14 f_iipc 4 3588 8952 = true := by decide +kernel
theorem part_iipd : scan (.fork initial deck) 14 f_iipd 4 4588 8953 = true := by decide +kernel
theorem part_iipf : scan (.fork initial deck) 14 f_iipf 4 6588 8955 = true := by decide +kernel
theorem part_iipj : scan (.fork initial deck) 14 f_iipj 4 10588 8959 = true := by decide +kernel
theorem part_iipl : scan (.fork initial deck) 14 f_iipl 4 12588 8961 = true := by decide +kernel
theorem part_iipn : scan (.fork initial deck) 14 f_iipn 4 14588 8963 = true := by decide +kernel
theorem part_iipo : scan (.fork initial deck) 14 f_iipo 4 15588 8964 = true := by decide +kernel
theorem part_iip : scan (.fork initial deck) 15 f_iip 3 1588 895 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iipa
  · apply takeCell
    · decide +kernel
    · exact part_iipb
  · apply takeCell
    · decide +kernel
    · exact part_iipc
  · apply takeCell
    · decide +kernel
    · exact part_iipd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iipf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iipj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iipl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iipn
  · apply takeCell
    · decide +kernel
    · exact part_iipo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iiqa : scan (.fork initial deck) 14 f_iiqa 4 1688 8960 = true := by decide +kernel
theorem part_iiqi : scan (.fork initial deck) 14 f_iiqi 4 9688 8968 = true := by decide +kernel
theorem part_iiqk : scan (.fork initial deck) 14 f_iiqk 4 11688 8970 = true := by decide +kernel
theorem part_iiqo : scan (.fork initial deck) 14 f_iiqo 4 15688 8974 = true := by decide +kernel
theorem part_iiqp : scan (.fork initial deck) 14 f_iiqp 4 16688 8975 = true := by decide +kernel
theorem part_iiqq : scan (.fork initial deck) 14 f_iiqq 4 17688 8976 = true := by decide +kernel
theorem part_iiqr : scan (.fork initial deck) 14 f_iiqr 4 18688 8977 = true := by decide +kernel
theorem part_iiqs : scan (.fork initial deck) 14 f_iiqs 4 19688 8978 = true := by decide +kernel
theorem part_iiq : scan (.fork initial deck) 15 f_iiq 3 1688 896 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iiqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiqk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iiqo
  · apply takeCell
    · decide +kernel
    · exact part_iiqp
  · apply takeCell
    · decide +kernel
    · exact part_iiqq
  · apply takeCell
    · decide +kernel
    · exact part_iiqr
  · apply takeCell
    · decide +kernel
    · exact part_iiqs

theorem part_iire : scan (.fork initial deck) 14 f_iire 4 5788 8974 = true := by decide +kernel
theorem part_iirf : scan (.fork initial deck) 14 f_iirf 4 6788 8975 = true := by decide +kernel
theorem part_iirh : scan (.fork initial deck) 14 f_iirh 4 8788 8977 = true := by decide +kernel
theorem part_iirj : scan (.fork initial deck) 14 f_iirj 4 10788 8979 = true := by decide +kernel
theorem part_iirk : scan (.fork initial deck) 14 f_iirk 4 11788 8980 = true := by decide +kernel
theorem part_iirl : scan (.fork initial deck) 14 f_iirl 4 12788 8981 = true := by decide +kernel
theorem part_iirm : scan (.fork initial deck) 14 f_iirm 4 13788 8982 = true := by decide +kernel
theorem part_iirnb : scan (.fork initial deck) 13 f_iirnb 5 24788 89831 = true := by decide +kernel
theorem part_iirnf : scan (.fork initial deck) 13 f_iirnf 5 64788 89835 = true := by decide +kernel
theorem part_iirnn : scan (.fork initial deck) 13 f_iirnn 5 144788 89843 = true := by decide +kernel
theorem part_iirno : scan (.fork initial deck) 13 f_iirno 5 154788 89844 = true := by decide +kernel
theorem part_iirnq : scan (.fork initial deck) 13 f_iirnq 5 174788 89846 = true := by decide +kernel
theorem part_iirnr : scan (.fork initial deck) 13 f_iirnr 5 184788 89847 = true := by decide +kernel
theorem part_iirn : scan (.fork initial deck) 14 f_iirn 4 14788 8983 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iirnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iirnf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iirnn
  · apply takeCell
    · decide +kernel
    · exact part_iirno
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iirnq
  · apply takeCell
    · decide +kernel
    · exact part_iirnr
  · decide +kernel

theorem part_iiro : scan (.fork initial deck) 14 f_iiro 4 15788 8984 = true := by decide +kernel
theorem part_iirp : scan (.fork initial deck) 14 f_iirp 4 16788 8985 = true := by decide +kernel
theorem part_iirq : scan (.fork initial deck) 14 f_iirq 4 17788 8986 = true := by decide +kernel
theorem part_iirr : scan (.fork initial deck) 14 f_iirr 4 18788 8987 = true := by decide +kernel
theorem part_iir : scan (.fork initial deck) 15 f_iir 3 1788 897 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iire
  · apply takeCell
    · decide +kernel
    · exact part_iirf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iirh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iirj
  · apply takeCell
    · decide +kernel
    · exact part_iirk
  · apply takeCell
    · decide +kernel
    · exact part_iirl
  · apply takeCell
    · decide +kernel
    · exact part_iirm
  · apply takeCell
    · decide +kernel
    · exact part_iirn
  · apply takeCell
    · decide +kernel
    · exact part_iiro
  · apply takeCell
    · decide +kernel
    · exact part_iirp
  · apply takeCell
    · decide +kernel
    · exact part_iirq
  · apply takeCell
    · decide +kernel
    · exact part_iirr
  · decide +kernel

theorem part_iisb : scan (.fork initial deck) 14 f_iisb 4 2888 8981 = true := by decide +kernel
theorem part_iisc : scan (.fork initial deck) 14 f_iisc 4 3888 8982 = true := by decide +kernel
theorem part_iisg : scan (.fork initial deck) 14 f_iisg 4 7888 8986 = true := by decide +kernel
theorem part_iisk : scan (.fork initial deck) 14 f_iisk 4 11888 8990 = true := by decide +kernel
theorem part_iisl : scan (.fork initial deck) 14 f_iisl 4 12888 8991 = true := by decide +kernel
theorem part_iism : scan (.fork initial deck) 14 f_iism 4 13888 8992 = true := by decide +kernel
theorem part_iisr : scan (.fork initial deck) 14 f_iisr 4 18888 8997 = true := by decide +kernel
theorem part_iissa : scan (.fork initial deck) 13 f_iissa 5 19888 89980 = true := by decide +kernel
theorem part_iisse : scan (.fork initial deck) 13 f_iisse 5 59888 89984 = true := by decide +kernel
theorem part_iissk : scan (.fork initial deck) 13 f_iissk 5 119888 89990 = true := by decide +kernel
theorem part_iissq : scan (.fork initial deck) 13 f_iissq 5 179888 89996 = true := by decide +kernel
theorem part_iisss : scan (.fork initial deck) 13 f_iisss 5 199888 89998 = true := by decide +kernel
theorem part_iiss : scan (.fork initial deck) 14 f_iiss 4 19888 8998 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iissa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iisse
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iissk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iissq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iisss

theorem part_iis : scan (.fork initial deck) 15 f_iis 3 1888 898 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iisb
  · apply takeCell
    · decide +kernel
    · exact part_iisc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iisg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iisk
  · apply takeCell
    · decide +kernel
    · exact part_iisl
  · apply takeCell
    · decide +kernel
    · exact part_iism
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iisr
  · apply takeCell
    · decide +kernel
    · exact part_iiss

theorem part_ii : scan (.fork initial deck) 16 f_ii 2 88 88 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iia
  · apply takeCell
    · decide +kernel
    · exact part_iib
  · apply takeCell
    · decide +kernel
    · exact part_iic
  · apply takeCell
    · decide +kernel
    · exact part_iid
  · apply takeCell
    · decide +kernel
    · exact part_iie
  · apply takeCell
    · decide +kernel
    · exact part_iif
  · apply takeCell
    · decide +kernel
    · exact part_iig
  · apply takeCell
    · decide +kernel
    · exact part_iih
  · apply takeCell
    · decide +kernel
    · exact part_iii
  · apply takeCell
    · decide +kernel
    · exact part_iij
  · apply takeCell
    · decide +kernel
    · exact part_iik
  · apply takeCell
    · decide +kernel
    · exact part_iil
  · apply takeCell
    · decide +kernel
    · exact part_iim
  · apply takeCell
    · decide +kernel
    · exact part_iin
  · apply takeCell
    · decide +kernel
    · exact part_iio
  · apply takeCell
    · decide +kernel
    · exact part_iip
  · apply takeCell
    · decide +kernel
    · exact part_iiq
  · apply takeCell
    · decide +kernel
    · exact part_iir
  · apply takeCell
    · decide +kernel
    · exact part_iis

theorem part_ijab : scan (.fork initial deck) 14 f_ijab 4 1098 8901 = true := by decide +kernel
theorem part_ijac : scan (.fork initial deck) 14 f_ijac 4 2098 8902 = true := by decide +kernel
theorem part_ijad : scan (.fork initial deck) 14 f_ijad 4 3098 8903 = true := by decide +kernel
theorem part_ijae : scan (.fork initial deck) 14 f_ijae 4 4098 8904 = true := by decide +kernel
theorem part_ijaf : scan (.fork initial deck) 14 f_ijaf 4 5098 8905 = true := by decide +kernel
theorem part_ijag : scan (.fork initial deck) 14 f_ijag 4 6098 8906 = true := by decide +kernel
theorem part_ijah : scan (.fork initial deck) 14 f_ijah 4 7098 8907 = true := by decide +kernel
theorem part_ijai : scan (.fork initial deck) 14 f_ijai 4 8098 8908 = true := by decide +kernel
theorem part_ijaj : scan (.fork initial deck) 14 f_ijaj 4 9098 8909 = true := by decide +kernel
theorem part_ijas : scan (.fork initial deck) 14 f_ijas 4 18098 8918 = true := by decide +kernel
theorem part_ija : scan (.fork initial deck) 15 f_ija 3 98 890 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijab
  · apply takeCell
    · decide +kernel
    · exact part_ijac
  · apply takeCell
    · decide +kernel
    · exact part_ijad
  · apply takeCell
    · decide +kernel
    · exact part_ijae
  · apply takeCell
    · decide +kernel
    · exact part_ijaf
  · apply takeCell
    · decide +kernel
    · exact part_ijag
  · apply takeCell
    · decide +kernel
    · exact part_ijah
  · apply takeCell
    · decide +kernel
    · exact part_ijai
  · apply takeCell
    · decide +kernel
    · exact part_ijaj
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
    · exact part_ijas

theorem part_ijba : scan (.fork initial deck) 14 f_ijba 4 198 8910 = true := by decide +kernel
theorem part_ijbc : scan (.fork initial deck) 14 f_ijbc 4 2198 8912 = true := by decide +kernel
theorem part_ijbd : scan (.fork initial deck) 14 f_ijbd 4 3198 8913 = true := by decide +kernel
theorem part_ijbf : scan (.fork initial deck) 14 f_ijbf 4 5198 8915 = true := by decide +kernel
theorem part_ijbg : scan (.fork initial deck) 14 f_ijbg 4 6198 8916 = true := by decide +kernel
theorem part_ijbhkh : scan (.fork initial deck) 12 f_ijbhkh 6 807198 891807 = true := by decide +kernel
theorem part_ijbhk : scan (.fork initial deck) 13 f_ijbhk 5 107198 89180 = true := by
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
    · exact part_ijbhkh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijbh : scan (.fork initial deck) 14 f_ijbh 4 7198 8917 = true := by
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
    · exact part_ijbhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijbi : scan (.fork initial deck) 14 f_ijbi 4 8198 8918 = true := by decide +kernel
theorem part_ijbk : scan (.fork initial deck) 14 f_ijbk 4 10198 8920 = true := by decide +kernel
theorem part_ijb : scan (.fork initial deck) 15 f_ijb 3 198 891 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ijba
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijbc
  · apply takeCell
    · decide +kernel
    · exact part_ijbd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijbf
  · apply takeCell
    · decide +kernel
    · exact part_ijbg
  · apply takeCell
    · decide +kernel
    · exact part_ijbh
  · apply takeCell
    · decide +kernel
    · exact part_ijbi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijca : scan (.fork initial deck) 14 f_ijca 4 298 8920 = true := by decide +kernel
theorem part_ijcb : scan (.fork initial deck) 14 f_ijcb 4 1298 8921 = true := by decide +kernel
theorem part_ijcc : scan (.fork initial deck) 14 f_ijcc 4 2298 8922 = true := by decide +kernel
theorem part_ijcd : scan (.fork initial deck) 14 f_ijcd 4 3298 8923 = true := by decide +kernel
theorem part_ijcf : scan (.fork initial deck) 14 f_ijcf 4 5298 8925 = true := by decide +kernel
theorem part_ijcg : scan (.fork initial deck) 14 f_ijcg 4 6298 8926 = true := by decide +kernel
theorem part_ijcj : scan (.fork initial deck) 14 f_ijcj 4 9298 8929 = true := by decide +kernel
theorem part_ijck : scan (.fork initial deck) 14 f_ijck 4 10298 8930 = true := by decide +kernel
theorem part_ijcl : scan (.fork initial deck) 14 f_ijcl 4 11298 8931 = true := by decide +kernel
theorem part_ijc : scan (.fork initial deck) 15 f_ijc 3 298 892 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ijca
  · apply takeCell
    · decide +kernel
    · exact part_ijcb
  · apply takeCell
    · decide +kernel
    · exact part_ijcc
  · apply takeCell
    · decide +kernel
    · exact part_ijcd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijcf
  · apply takeCell
    · decide +kernel
    · exact part_ijcg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijcj
  · apply takeCell
    · decide +kernel
    · exact part_ijck
  · apply takeCell
    · decide +kernel
    · exact part_ijcl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijdd : scan (.fork initial deck) 14 f_ijdd 4 3398 8933 = true := by decide +kernel
theorem part_ijde : scan (.fork initial deck) 14 f_ijde 4 4398 8934 = true := by decide +kernel
theorem part_ijdf : scan (.fork initial deck) 14 f_ijdf 4 5398 8935 = true := by decide +kernel
theorem part_ijdg : scan (.fork initial deck) 14 f_ijdg 4 6398 8936 = true := by decide +kernel
theorem part_ijdh : scan (.fork initial deck) 14 f_ijdh 4 7398 8937 = true := by decide +kernel
theorem part_ijdi : scan (.fork initial deck) 14 f_ijdi 4 8398 8938 = true := by decide +kernel
theorem part_ijdl : scan (.fork initial deck) 14 f_ijdl 4 11398 8941 = true := by decide +kernel
theorem part_ijdm : scan (.fork initial deck) 14 f_ijdm 4 12398 8942 = true := by decide +kernel
theorem part_ijd : scan (.fork initial deck) 15 f_ijd 3 398 893 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijdd
  · apply takeCell
    · decide +kernel
    · exact part_ijde
  · apply takeCell
    · decide +kernel
    · exact part_ijdf
  · apply takeCell
    · decide +kernel
    · exact part_ijdg
  · apply takeCell
    · decide +kernel
    · exact part_ijdh
  · apply takeCell
    · decide +kernel
    · exact part_ijdi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijdl
  · apply takeCell
    · decide +kernel
    · exact part_ijdm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ije : scan (.fork initial deck) 15 f_ije 3 498 894 = true := by decide +kernel
theorem part_ijfb : scan (.fork initial deck) 14 f_ijfb 4 1598 8951 = true := by decide +kernel
theorem part_ijff : scan (.fork initial deck) 14 f_ijff 4 5598 8955 = true := by decide +kernel
theorem part_ijfg : scan (.fork initial deck) 14 f_ijfg 4 6598 8956 = true := by decide +kernel
theorem part_ijfh : scan (.fork initial deck) 14 f_ijfh 4 7598 8957 = true := by decide +kernel
theorem part_ijfj : scan (.fork initial deck) 14 f_ijfj 4 9598 8959 = true := by decide +kernel
theorem part_ijfn : scan (.fork initial deck) 14 f_ijfn 4 13598 8963 = true := by decide +kernel
theorem part_ijfo : scan (.fork initial deck) 14 f_ijfo 4 14598 8964 = true := by decide +kernel
theorem part_ijf : scan (.fork initial deck) 15 f_ijf 3 598 895 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijfb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijff
  · apply takeCell
    · decide +kernel
    · exact part_ijfg
  · apply takeCell
    · decide +kernel
    · exact part_ijfh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijfn
  · apply takeCell
    · decide +kernel
    · exact part_ijfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijgd : scan (.fork initial deck) 14 f_ijgd 4 3698 8963 = true := by decide +kernel
theorem part_ijgf : scan (.fork initial deck) 14 f_ijgf 4 5698 8965 = true := by decide +kernel
theorem part_ijgg : scan (.fork initial deck) 14 f_ijgg 4 6698 8966 = true := by decide +kernel
theorem part_ijgi : scan (.fork initial deck) 14 f_ijgi 4 8698 8968 = true := by decide +kernel
theorem part_ijgj : scan (.fork initial deck) 14 f_ijgj 4 9698 8969 = true := by decide +kernel
theorem part_ijgk : scan (.fork initial deck) 14 f_ijgk 4 10698 8970 = true := by decide +kernel
theorem part_ijgl : scan (.fork initial deck) 14 f_ijgl 4 11698 8971 = true := by decide +kernel
theorem part_ijgm : scan (.fork initial deck) 14 f_ijgm 4 12698 8972 = true := by decide +kernel
theorem part_ijg : scan (.fork initial deck) 15 f_ijg 3 698 896 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijgd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijgf
  · apply takeCell
    · decide +kernel
    · exact part_ijgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijgi
  · apply takeCell
    · decide +kernel
    · exact part_ijgj
  · apply takeCell
    · decide +kernel
    · exact part_ijgk
  · apply takeCell
    · decide +kernel
    · exact part_ijgl
  · apply takeCell
    · decide +kernel
    · exact part_ijgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijha : scan (.fork initial deck) 14 f_ijha 4 798 8970 = true := by decide +kernel
theorem part_ijhe : scan (.fork initial deck) 14 f_ijhe 4 4798 8974 = true := by decide +kernel
theorem part_ijhf : scan (.fork initial deck) 14 f_ijhf 4 5798 8975 = true := by decide +kernel
theorem part_ijhg : scan (.fork initial deck) 14 f_ijhg 4 6798 8976 = true := by decide +kernel
theorem part_ijhh : scan (.fork initial deck) 14 f_ijhh 4 7798 8977 = true := by decide +kernel
theorem part_ijhi : scan (.fork initial deck) 14 f_ijhi 4 8798 8978 = true := by decide +kernel
theorem part_ijhk : scan (.fork initial deck) 14 f_ijhk 4 10798 8980 = true := by decide +kernel
theorem part_ijhl : scan (.fork initial deck) 14 f_ijhl 4 11798 8981 = true := by decide +kernel
theorem part_ijho : scan (.fork initial deck) 14 f_ijho 4 14798 8984 = true := by decide +kernel
theorem part_ijh : scan (.fork initial deck) 15 f_ijh 3 798 897 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ijha
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijhe
  · apply takeCell
    · decide +kernel
    · exact part_ijhf
  · apply takeCell
    · decide +kernel
    · exact part_ijhg
  · apply takeCell
    · decide +kernel
    · exact part_ijhh
  · apply takeCell
    · decide +kernel
    · exact part_ijhi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijhk
  · apply takeCell
    · decide +kernel
    · exact part_ijhl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijif : scan (.fork initial deck) 14 f_ijif 4 5898 8985 = true := by decide +kernel
theorem part_ijig : scan (.fork initial deck) 14 f_ijig 4 6898 8986 = true := by decide +kernel
theorem part_ijii : scan (.fork initial deck) 14 f_ijii 4 8898 8988 = true := by decide +kernel
theorem part_ijij : scan (.fork initial deck) 14 f_ijij 4 9898 8989 = true := by decide +kernel
theorem part_ijik : scan (.fork initial deck) 14 f_ijik 4 10898 8990 = true := by decide +kernel
theorem part_ijin : scan (.fork initial deck) 14 f_ijin 4 13898 8993 = true := by decide +kernel
theorem part_iji : scan (.fork initial deck) 15 f_iji 3 898 898 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijif
  · apply takeCell
    · decide +kernel
    · exact part_ijig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijii
  · apply takeCell
    · decide +kernel
    · exact part_ijij
  · apply takeCell
    · decide +kernel
    · exact part_ijik
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ijja : scan (.fork initial deck) 14 f_ijja 4 998 8990 = true := by decide +kernel
theorem part_ijjc : scan (.fork initial deck) 14 f_ijjc 4 2998 8992 = true := by decide +kernel
theorem part_ijjf : scan (.fork initial deck) 14 f_ijjf 4 5998 8995 = true := by decide +kernel
theorem part_ijjg : scan (.fork initial deck) 14 f_ijjg 4 6998 8996 = true := by decide +kernel
theorem part_ijjh : scan (.fork initial deck) 14 f_ijjh 4 7998 8997 = true := by decide +kernel
theorem part_ijji : scan (.fork initial deck) 14 f_ijji 4 8998 8998 = true := by decide +kernel
theorem part_ijjj : scan (.fork initial deck) 14 f_ijjj 4 9998 8999 = true := by decide +kernel
theorem part_ijjo : scan (.fork initial deck) 14 f_ijjo 4 14998 9004 = true := by decide +kernel
theorem part_ijjp : scan (.fork initial deck) 14 f_ijjp 4 15998 9005 = true := by decide +kernel
theorem part_ijjr : scan (.fork initial deck) 14 f_ijjr 4 17998 9007 = true := by decide +kernel
theorem part_ijjs : scan (.fork initial deck) 14 f_ijjs 4 18998 9008 = true := by decide +kernel
theorem part_ijj : scan (.fork initial deck) 15 f_ijj 3 998 899 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ijja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijjc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijjf
  · apply takeCell
    · decide +kernel
    · exact part_ijjg
  · apply takeCell
    · decide +kernel
    · exact part_ijjh
  · apply takeCell
    · decide +kernel
    · exact part_ijji
  · apply takeCell
    · decide +kernel
    · exact part_ijjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijjo
  · apply takeCell
    · decide +kernel
    · exact part_ijjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijjr
  · apply takeCell
    · decide +kernel
    · exact part_ijjs

theorem part_ijk : scan (.fork initial deck) 15 f_ijk 3 1098 900 = true := by decide +kernel
theorem part_ijn : scan (.fork initial deck) 15 f_ijn 3 1398 903 = true := by decide +kernel
theorem part_ijo : scan (.fork initial deck) 15 f_ijo 3 1498 904 = true := by decide +kernel
theorem part_ijp : scan (.fork initial deck) 15 f_ijp 3 1598 905 = true := by decide +kernel
theorem part_ijq : scan (.fork initial deck) 15 f_ijq 3 1698 906 = true := by decide +kernel
theorem part_ijr : scan (.fork initial deck) 15 f_ijr 3 1798 907 = true := by decide +kernel
theorem part_ij : scan (.fork initial deck) 16 f_ij 2 98 89 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ija
  · apply takeCell
    · decide +kernel
    · exact part_ijb
  · apply takeCell
    · decide +kernel
    · exact part_ijc
  · apply takeCell
    · decide +kernel
    · exact part_ijd
  · apply takeCell
    · decide +kernel
    · exact part_ije
  · apply takeCell
    · decide +kernel
    · exact part_ijf
  · apply takeCell
    · decide +kernel
    · exact part_ijg
  · apply takeCell
    · decide +kernel
    · exact part_ijh
  · apply takeCell
    · decide +kernel
    · exact part_iji
  · apply takeCell
    · decide +kernel
    · exact part_ijj
  · apply takeCell
    · decide +kernel
    · exact part_ijk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ijn
  · apply takeCell
    · decide +kernel
    · exact part_ijo
  · apply takeCell
    · decide +kernel
    · exact part_ijp
  · apply takeCell
    · decide +kernel
    · exact part_ijq
  · apply takeCell
    · decide +kernel
    · exact part_ijr
  · decide +kernel

theorem part_ika : scan (.fork initial deck) 15 f_ika 3 108 900 = true := by decide +kernel
theorem part_ikb : scan (.fork initial deck) 15 f_ikb 3 208 901 = true := by decide +kernel
theorem part_ikca : scan (.fork initial deck) 14 f_ikca 4 308 9020 = true := by decide +kernel
theorem part_ikcc : scan (.fork initial deck) 14 f_ikcc 4 2308 9022 = true := by decide +kernel
theorem part_ikce : scan (.fork initial deck) 14 f_ikce 4 4308 9024 = true := by decide +kernel
theorem part_ikcg : scan (.fork initial deck) 14 f_ikcg 4 6308 9026 = true := by decide +kernel
theorem part_ikck : scan (.fork initial deck) 14 f_ikck 4 10308 9030 = true := by decide +kernel
theorem part_ikcl : scan (.fork initial deck) 14 f_ikcl 4 11308 9031 = true := by decide +kernel
theorem part_ikcm : scan (.fork initial deck) 14 f_ikcm 4 12308 9032 = true := by decide +kernel
theorem part_ikco : scan (.fork initial deck) 14 f_ikco 4 14308 9034 = true := by decide +kernel
theorem part_ikcp : scan (.fork initial deck) 14 f_ikcp 4 15308 9035 = true := by decide +kernel
theorem part_ikc : scan (.fork initial deck) 15 f_ikc 3 308 902 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ikca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikck
  · apply takeCell
    · decide +kernel
    · exact part_ikcl
  · apply takeCell
    · decide +kernel
    · exact part_ikcm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikco
  · apply takeCell
    · decide +kernel
    · exact part_ikcp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ikd : scan (.fork initial deck) 15 f_ikd 3 408 903 = true := by decide +kernel
theorem part_ikec : scan (.fork initial deck) 14 f_ikec 4 2508 9042 = true := by decide +kernel
theorem part_ikee : scan (.fork initial deck) 14 f_ikee 4 4508 9044 = true := by decide +kernel
theorem part_ikeg : scan (.fork initial deck) 14 f_ikeg 4 6508 9046 = true := by decide +kernel
theorem part_ikei : scan (.fork initial deck) 14 f_ikei 4 8508 9048 = true := by decide +kernel
theorem part_ikej : scan (.fork initial deck) 14 f_ikej 4 9508 9049 = true := by decide +kernel
theorem part_ikek : scan (.fork initial deck) 14 f_ikek 4 10508 9050 = true := by decide +kernel
theorem part_ikel : scan (.fork initial deck) 14 f_ikel 4 11508 9051 = true := by decide +kernel
theorem part_ikem : scan (.fork initial deck) 14 f_ikem 4 12508 9052 = true := by decide +kernel
theorem part_ikeo : scan (.fork initial deck) 14 f_ikeo 4 14508 9054 = true := by decide +kernel
theorem part_ikeq : scan (.fork initial deck) 14 f_ikeq 4 16508 9056 = true := by decide +kernel
theorem part_ike : scan (.fork initial deck) 15 f_ike 3 508 904 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikei
  · apply takeCell
    · decide +kernel
    · exact part_ikej
  · apply takeCell
    · decide +kernel
    · exact part_ikek
  · apply takeCell
    · decide +kernel
    · exact part_ikel
  · apply takeCell
    · decide +kernel
    · exact part_ikem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikeq
  · decide +kernel
  · decide +kernel

theorem part_ikfb : scan (.fork initial deck) 14 f_ikfb 4 1608 9051 = true := by decide +kernel
theorem part_ikff : scan (.fork initial deck) 14 f_ikff 4 5608 9055 = true := by decide +kernel
theorem part_ikfg : scan (.fork initial deck) 14 f_ikfg 4 6608 9056 = true := by decide +kernel
theorem part_ikfk : scan (.fork initial deck) 14 f_ikfk 4 10608 9060 = true := by decide +kernel
theorem part_ikfl : scan (.fork initial deck) 14 f_ikfl 4 11608 9061 = true := by decide +kernel
theorem part_ikf : scan (.fork initial deck) 15 f_ikf 3 608 905 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikfb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikff
  · apply takeCell
    · decide +kernel
    · exact part_ikfg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikfk
  · apply takeCell
    · decide +kernel
    · exact part_ikfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ikga : scan (.fork initial deck) 14 f_ikga 4 708 9060 = true := by decide +kernel
theorem part_ikge : scan (.fork initial deck) 14 f_ikge 4 4708 9064 = true := by decide +kernel
theorem part_ikgf : scan (.fork initial deck) 14 f_ikgf 4 5708 9065 = true := by decide +kernel
theorem part_ikgg : scan (.fork initial deck) 14 f_ikgg 4 6708 9066 = true := by decide +kernel
theorem part_ikgi : scan (.fork initial deck) 14 f_ikgi 4 8708 9068 = true := by decide +kernel
theorem part_ikgj : scan (.fork initial deck) 14 f_ikgj 4 9708 9069 = true := by decide +kernel
theorem part_ikgk : scan (.fork initial deck) 14 f_ikgk 4 10708 9070 = true := by decide +kernel
theorem part_ikgl : scan (.fork initial deck) 14 f_ikgl 4 11708 9071 = true := by decide +kernel
theorem part_ikgo : scan (.fork initial deck) 14 f_ikgo 4 14708 9074 = true := by decide +kernel
theorem part_ikgq : scan (.fork initial deck) 14 f_ikgq 4 16708 9076 = true := by decide +kernel
theorem part_ikg : scan (.fork initial deck) 15 f_ikg 3 708 906 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ikga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikge
  · apply takeCell
    · decide +kernel
    · exact part_ikgf
  · apply takeCell
    · decide +kernel
    · exact part_ikgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikgi
  · apply takeCell
    · decide +kernel
    · exact part_ikgj
  · apply takeCell
    · decide +kernel
    · exact part_ikgk
  · apply takeCell
    · decide +kernel
    · exact part_ikgl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikgo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikgq
  · decide +kernel
  · decide +kernel

theorem part_ikh : scan (.fork initial deck) 15 f_ikh 3 808 907 = true := by decide +kernel
theorem part_ikig : scan (.fork initial deck) 14 f_ikig 4 6908 9086 = true := by decide +kernel
theorem part_ikih : scan (.fork initial deck) 14 f_ikih 4 7908 9087 = true := by decide +kernel
theorem part_ikii : scan (.fork initial deck) 14 f_ikii 4 8908 9088 = true := by decide +kernel
theorem part_ikik : scan (.fork initial deck) 14 f_ikik 4 10908 9090 = true := by decide +kernel
theorem part_ikil : scan (.fork initial deck) 14 f_ikil 4 11908 9091 = true := by decide +kernel
theorem part_ikim : scan (.fork initial deck) 14 f_ikim 4 12908 9092 = true := by decide +kernel
theorem part_ikin : scan (.fork initial deck) 14 f_ikin 4 13908 9093 = true := by decide +kernel
theorem part_ikio : scan (.fork initial deck) 14 f_ikio 4 14908 9094 = true := by decide +kernel
theorem part_ikip : scan (.fork initial deck) 14 f_ikip 4 15908 9095 = true := by decide +kernel
theorem part_iki : scan (.fork initial deck) 15 f_iki 3 908 908 = true := by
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
    · exact part_ikig
  · apply takeCell
    · decide +kernel
    · exact part_ikih
  · apply takeCell
    · decide +kernel
    · exact part_ikii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikik
  · apply takeCell
    · decide +kernel
    · exact part_ikil
  · apply takeCell
    · decide +kernel
    · exact part_ikim
  · apply takeCell
    · decide +kernel
    · exact part_ikin
  · apply takeCell
    · decide +kernel
    · exact part_ikio
  · apply takeCell
    · decide +kernel
    · exact part_ikip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ikjc : scan (.fork initial deck) 14 f_ikjc 4 3008 9092 = true := by decide +kernel
theorem part_ikjd : scan (.fork initial deck) 14 f_ikjd 4 4008 9093 = true := by decide +kernel
theorem part_ikji : scan (.fork initial deck) 14 f_ikji 4 9008 9098 = true := by decide +kernel
theorem part_ikjj : scan (.fork initial deck) 14 f_ikjj 4 10008 9099 = true := by decide +kernel
theorem part_ikjk : scan (.fork initial deck) 14 f_ikjk 4 11008 9100 = true := by decide +kernel
theorem part_ikjnf : scan (.fork initial deck) 13 f_ikjnf 5 64008 91035 = true := by decide +kernel
theorem part_ikjno : scan (.fork initial deck) 13 f_ikjno 5 154008 91044 = true := by decide +kernel
theorem part_ikjn : scan (.fork initial deck) 14 f_ikjn 4 14008 9103 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikjnf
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
    · exact part_ikjno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ikjp : scan (.fork initial deck) 14 f_ikjp 4 16008 9105 = true := by decide +kernel
theorem part_ikjq : scan (.fork initial deck) 14 f_ikjq 4 17008 9106 = true := by decide +kernel
theorem part_ikj : scan (.fork initial deck) 15 f_ikj 3 1008 909 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikjc
  · apply takeCell
    · decide +kernel
    · exact part_ikjd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikji
  · apply takeCell
    · decide +kernel
    · exact part_ikjj
  · apply takeCell
    · decide +kernel
    · exact part_ikjk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikjn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikjp
  · apply takeCell
    · decide +kernel
    · exact part_ikjq
  · decide +kernel
  · decide +kernel

theorem part_ikki : scan (.fork initial deck) 14 f_ikki 4 9108 9108 = true := by decide +kernel
theorem part_ikkj : scan (.fork initial deck) 14 f_ikkj 4 10108 9109 = true := by decide +kernel
theorem part_ikkk : scan (.fork initial deck) 14 f_ikkk 4 11108 9110 = true := by decide +kernel
theorem part_ikkl : scan (.fork initial deck) 14 f_ikkl 4 12108 9111 = true := by decide +kernel
theorem part_ikkm : scan (.fork initial deck) 14 f_ikkm 4 13108 9112 = true := by decide +kernel
theorem part_ikko : scan (.fork initial deck) 14 f_ikko 4 15108 9114 = true := by decide +kernel
theorem part_ikkq : scan (.fork initial deck) 14 f_ikkq 4 17108 9116 = true := by decide +kernel
theorem part_ikkr : scan (.fork initial deck) 14 f_ikkr 4 18108 9117 = true := by decide +kernel
theorem part_ikks : scan (.fork initial deck) 14 f_ikks 4 19108 9118 = true := by decide +kernel
theorem part_ikk : scan (.fork initial deck) 15 f_ikk 3 1108 910 = true := by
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
    · exact part_ikki
  · apply takeCell
    · decide +kernel
    · exact part_ikkj
  · apply takeCell
    · decide +kernel
    · exact part_ikkk
  · apply takeCell
    · decide +kernel
    · exact part_ikkl
  · apply takeCell
    · decide +kernel
    · exact part_ikkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikkq
  · apply takeCell
    · decide +kernel
    · exact part_ikkr
  · apply takeCell
    · decide +kernel
    · exact part_ikks

theorem part_ikl : scan (.fork initial deck) 15 f_ikl 3 1208 911 = true := by decide +kernel
theorem part_ikm : scan (.fork initial deck) 15 f_ikm 3 1308 912 = true := by decide +kernel
theorem part_ikn : scan (.fork initial deck) 15 f_ikn 3 1408 913 = true := by decide +kernel
theorem part_ikoo : scan (.fork initial deck) 14 f_ikoo 4 15508 9154 = true := by decide +kernel
theorem part_ikoq : scan (.fork initial deck) 14 f_ikoq 4 17508 9156 = true := by decide +kernel
theorem part_ikos : scan (.fork initial deck) 14 f_ikos 4 19508 9158 = true := by decide +kernel
theorem part_iko : scan (.fork initial deck) 15 f_iko 3 1508 914 = true := by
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
    · exact part_ikoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ikos

theorem part_ikp : scan (.fork initial deck) 15 f_ikp 3 1608 915 = true := by decide +kernel
theorem part_ikq : scan (.fork initial deck) 15 f_ikq 3 1708 916 = true := by decide +kernel
theorem part_ikr : scan (.fork initial deck) 15 f_ikr 3 1808 917 = true := by decide +kernel
theorem part_iks : scan (.fork initial deck) 15 f_iks 3 1908 918 = true := by decide +kernel
theorem part_ik : scan (.fork initial deck) 16 f_ik 2 108 90 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ika
  · apply takeCell
    · decide +kernel
    · exact part_ikb
  · apply takeCell
    · decide +kernel
    · exact part_ikc
  · apply takeCell
    · decide +kernel
    · exact part_ikd
  · apply takeCell
    · decide +kernel
    · exact part_ike
  · apply takeCell
    · decide +kernel
    · exact part_ikf
  · apply takeCell
    · decide +kernel
    · exact part_ikg
  · apply takeCell
    · decide +kernel
    · exact part_ikh
  · apply takeCell
    · decide +kernel
    · exact part_iki
  · apply takeCell
    · decide +kernel
    · exact part_ikj
  · apply takeCell
    · decide +kernel
    · exact part_ikk
  · apply takeCell
    · decide +kernel
    · exact part_ikl
  · apply takeCell
    · decide +kernel
    · exact part_ikm
  · apply takeCell
    · decide +kernel
    · exact part_ikn
  · apply takeCell
    · decide +kernel
    · exact part_iko
  · apply takeCell
    · decide +kernel
    · exact part_ikp
  · apply takeCell
    · decide +kernel
    · exact part_ikq
  · apply takeCell
    · decide +kernel
    · exact part_ikr
  · apply takeCell
    · decide +kernel
    · exact part_iks

theorem part_ila : scan (.fork initial deck) 15 f_ila 3 118 910 = true := by decide +kernel
theorem part_ilb : scan (.fork initial deck) 15 f_ilb 3 218 911 = true := by decide +kernel
theorem part_ilc : scan (.fork initial deck) 15 f_ilc 3 318 912 = true := by decide +kernel
theorem part_ilde : scan (.fork initial deck) 14 f_ilde 4 4418 9134 = true := by decide +kernel
theorem part_ildf : scan (.fork initial deck) 14 f_ildf 4 5418 9135 = true := by decide +kernel
theorem part_ildg : scan (.fork initial deck) 14 f_ildg 4 6418 9136 = true := by decide +kernel
theorem part_ildhoi : scan (.fork initial deck) 12 f_ildhoi 6 947418 913848 = true := by decide +kernel
theorem part_ildhok : scan (.fork initial deck) 12 f_ildhok 6 1147418 913850 = true := by decide +kernel
theorem part_ildhol : scan (.fork initial deck) 12 f_ildhol 6 1247418 913851 = true := by decide +kernel
theorem part_ildho : scan (.fork initial deck) 13 f_ildho 5 147418 91384 = true := by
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
    · exact part_ildhoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ildhok
  · apply takeCell
    · decide +kernel
    · exact part_ildhol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ildh : scan (.fork initial deck) 14 f_ildh 4 7418 9137 = true := by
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
    · exact part_ildho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ildi : scan (.fork initial deck) 14 f_ildi 4 8418 9138 = true := by decide +kernel
theorem part_ild : scan (.fork initial deck) 15 f_ild 3 418 913 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ilde
  · apply takeCell
    · decide +kernel
    · exact part_ildf
  · apply takeCell
    · decide +kernel
    · exact part_ildg
  · apply takeCell
    · decide +kernel
    · exact part_ildh
  · apply takeCell
    · decide +kernel
    · exact part_ildi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ile : scan (.fork initial deck) 15 f_ile 3 518 914 = true := by decide +kernel
theorem part_ilf : scan (.fork initial deck) 15 f_ilf 3 618 915 = true := by decide +kernel
theorem part_ilg : scan (.fork initial deck) 15 f_ilg 3 718 916 = true := by decide +kernel
theorem part_ilhf : scan (.fork initial deck) 14 f_ilhf 4 5818 9175 = true := by decide +kernel
theorem part_ilhh : scan (.fork initial deck) 14 f_ilhh 4 7818 9177 = true := by decide +kernel
theorem part_ilhi : scan (.fork initial deck) 14 f_ilhi 4 8818 9178 = true := by decide +kernel
theorem part_ilhj : scan (.fork initial deck) 14 f_ilhj 4 9818 9179 = true := by decide +kernel
theorem part_ilhl : scan (.fork initial deck) 14 f_ilhl 4 11818 9181 = true := by decide +kernel
theorem part_ilhp : scan (.fork initial deck) 14 f_ilhp 4 15818 9185 = true := by decide +kernel
theorem part_ilh : scan (.fork initial deck) 15 f_ilh 3 818 917 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ilhf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ilhh
  · apply takeCell
    · decide +kernel
    · exact part_ilhi
  · apply takeCell
    · decide +kernel
    · exact part_ilhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ilhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ilhp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ili : scan (.fork initial deck) 15 f_ili 3 918 918 = true := by decide +kernel
theorem part_ilj : scan (.fork initial deck) 15 f_ilj 3 1018 919 = true := by decide +kernel
theorem part_ilk : scan (.fork initial deck) 15 f_ilk 3 1118 920 = true := by decide +kernel
theorem part_ill : scan (.fork initial deck) 15 f_ill 3 1218 921 = true := by decide +kernel
theorem part_ilm : scan (.fork initial deck) 15 f_ilm 3 1318 922 = true := by decide +kernel
theorem part_il : scan (.fork initial deck) 16 f_il 2 118 91 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ila
  · apply takeCell
    · decide +kernel
    · exact part_ilb
  · apply takeCell
    · decide +kernel
    · exact part_ilc
  · apply takeCell
    · decide +kernel
    · exact part_ild
  · apply takeCell
    · decide +kernel
    · exact part_ile
  · apply takeCell
    · decide +kernel
    · exact part_ilf
  · apply takeCell
    · decide +kernel
    · exact part_ilg
  · apply takeCell
    · decide +kernel
    · exact part_ilh
  · apply takeCell
    · decide +kernel
    · exact part_ili
  · apply takeCell
    · decide +kernel
    · exact part_ilj
  · apply takeCell
    · decide +kernel
    · exact part_ilk
  · apply takeCell
    · decide +kernel
    · exact part_ill
  · apply takeCell
    · decide +kernel
    · exact part_ilm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ima : scan (.fork initial deck) 15 f_ima 3 128 920 = true := by decide +kernel
theorem part_imc : scan (.fork initial deck) 15 f_imc 3 328 922 = true := by decide +kernel
theorem part_ime : scan (.fork initial deck) 15 f_ime 3 528 924 = true := by decide +kernel
theorem part_imf : scan (.fork initial deck) 15 f_imf 3 628 925 = true := by decide +kernel
theorem part_img : scan (.fork initial deck) 15 f_img 3 728 926 = true := by decide +kernel
theorem part_imhef : scan (.fork initial deck) 13 f_imhef 5 54828 92745 = true := by decide +kernel
theorem part_imheg : scan (.fork initial deck) 13 f_imheg 5 64828 92746 = true := by decide +kernel
theorem part_imhe : scan (.fork initial deck) 14 f_imhe 4 4828 9274 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imhef
  · apply takeCell
    · decide +kernel
    · exact part_imheg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_imhg : scan (.fork initial deck) 14 f_imhg 4 6828 9276 = true := by decide +kernel
theorem part_imhh : scan (.fork initial deck) 14 f_imhh 4 7828 9277 = true := by decide +kernel
theorem part_imh : scan (.fork initial deck) 15 f_imh 3 828 927 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imhe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imhg
  · apply takeCell
    · decide +kernel
    · exact part_imhh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_imi : scan (.fork initial deck) 15 f_imi 3 928 928 = true := by decide +kernel
theorem part_imj : scan (.fork initial deck) 15 f_imj 3 1028 929 = true := by decide +kernel
theorem part_imkh : scan (.fork initial deck) 14 f_imkh 4 8128 9307 = true := by decide +kernel
theorem part_imkj : scan (.fork initial deck) 14 f_imkj 4 10128 9309 = true := by decide +kernel
theorem part_imkk : scan (.fork initial deck) 14 f_imkk 4 11128 9310 = true := by decide +kernel
theorem part_imkm : scan (.fork initial deck) 14 f_imkm 4 13128 9312 = true := by decide +kernel
theorem part_imkoj : scan (.fork initial deck) 13 f_imkoj 5 105128 93149 = true := by decide +kernel
theorem part_imkol : scan (.fork initial deck) 13 f_imkol 5 125128 93151 = true := by decide +kernel
theorem part_imko : scan (.fork initial deck) 14 f_imko 4 15128 9314 = true := by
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
    · exact part_imkoj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imkol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_imks : scan (.fork initial deck) 14 f_imks 4 19128 9318 = true := by decide +kernel
theorem part_imk : scan (.fork initial deck) 15 f_imk 3 1128 930 = true := by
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
    · exact part_imkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imkj
  · apply takeCell
    · decide +kernel
    · exact part_imkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imks

theorem part_imlg : scan (.fork initial deck) 14 f_imlg 4 7228 9316 = true := by decide +kernel
theorem part_imll : scan (.fork initial deck) 14 f_imll 4 12228 9321 = true := by decide +kernel
theorem part_imlm : scan (.fork initial deck) 14 f_imlm 4 13228 9322 = true := by decide +kernel
theorem part_imln : scan (.fork initial deck) 14 f_imln 4 14228 9323 = true := by decide +kernel
theorem part_imlo : scan (.fork initial deck) 14 f_imlo 4 15228 9324 = true := by decide +kernel
theorem part_imlp : scan (.fork initial deck) 14 f_imlp 4 16228 9325 = true := by decide +kernel
theorem part_imlq : scan (.fork initial deck) 14 f_imlq 4 17228 9326 = true := by decide +kernel
theorem part_iml : scan (.fork initial deck) 15 f_iml 3 1228 931 = true := by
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
    · exact part_imlg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imll
  · apply takeCell
    · decide +kernel
    · exact part_imlm
  · apply takeCell
    · decide +kernel
    · exact part_imln
  · apply takeCell
    · decide +kernel
    · exact part_imlo
  · apply takeCell
    · decide +kernel
    · exact part_imlp
  · apply takeCell
    · decide +kernel
    · exact part_imlq
  · decide +kernel
  · decide +kernel

theorem part_immi : scan (.fork initial deck) 14 f_immi 4 9328 9328 = true := by decide +kernel
theorem part_immm : scan (.fork initial deck) 14 f_immm 4 13328 9332 = true := by decide +kernel
theorem part_immn : scan (.fork initial deck) 14 f_immn 4 14328 9333 = true := by decide +kernel
theorem part_immq : scan (.fork initial deck) 14 f_immq 4 17328 9336 = true := by decide +kernel
theorem part_immr : scan (.fork initial deck) 14 f_immr 4 18328 9337 = true := by decide +kernel
theorem part_imm : scan (.fork initial deck) 15 f_imm 3 1328 932 = true := by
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
    · exact part_immi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_immm
  · apply takeCell
    · decide +kernel
    · exact part_immn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_immq
  · apply takeCell
    · decide +kernel
    · exact part_immr
  · decide +kernel

theorem part_imn : scan (.fork initial deck) 15 f_imn 3 1428 933 = true := by decide +kernel
theorem part_imo : scan (.fork initial deck) 15 f_imo 3 1528 934 = true := by decide +kernel
theorem part_imq : scan (.fork initial deck) 15 f_imq 3 1728 936 = true := by decide +kernel
theorem part_imr : scan (.fork initial deck) 15 f_imr 3 1828 937 = true := by decide +kernel
theorem part_im : scan (.fork initial deck) 16 f_im 2 128 92 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ima
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ime
  · apply takeCell
    · decide +kernel
    · exact part_imf
  · apply takeCell
    · decide +kernel
    · exact part_img
  · apply takeCell
    · decide +kernel
    · exact part_imh
  · apply takeCell
    · decide +kernel
    · exact part_imi
  · apply takeCell
    · decide +kernel
    · exact part_imj
  · apply takeCell
    · decide +kernel
    · exact part_imk
  · apply takeCell
    · decide +kernel
    · exact part_iml
  · apply takeCell
    · decide +kernel
    · exact part_imm
  · apply takeCell
    · decide +kernel
    · exact part_imn
  · apply takeCell
    · decide +kernel
    · exact part_imo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_imq
  · apply takeCell
    · decide +kernel
    · exact part_imr
  · decide +kernel

theorem part_inb : scan (.fork initial deck) 15 f_inb 3 238 931 = true := by decide +kernel
theorem part_ind : scan (.fork initial deck) 15 f_ind 3 438 933 = true := by decide +kernel
theorem part_ine : scan (.fork initial deck) 15 f_ine 3 538 934 = true := by decide +kernel
theorem part_inf : scan (.fork initial deck) 15 f_inf 3 638 935 = true := by decide +kernel
theorem part_ing : scan (.fork initial deck) 15 f_ing 3 738 936 = true := by decide +kernel
theorem part_inhc : scan (.fork initial deck) 14 f_inhc 4 2838 9372 = true := by decide +kernel
theorem part_inhde : scan (.fork initial deck) 13 f_inhde 5 43838 93734 = true := by decide +kernel
theorem part_inhdf : scan (.fork initial deck) 13 f_inhdf 5 53838 93735 = true := by decide +kernel
theorem part_inhd : scan (.fork initial deck) 14 f_inhd 4 3838 9373 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inhde
  · apply takeCell
    · decide +kernel
    · exact part_inhdf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_inhe : scan (.fork initial deck) 14 f_inhe 4 4838 9374 = true := by decide +kernel
theorem part_inhi : scan (.fork initial deck) 14 f_inhi 4 8838 9378 = true := by decide +kernel
theorem part_inhl : scan (.fork initial deck) 14 f_inhl 4 11838 9381 = true := by decide +kernel
theorem part_inhm : scan (.fork initial deck) 14 f_inhm 4 12838 9382 = true := by decide +kernel
theorem part_inh : scan (.fork initial deck) 15 f_inh 3 838 937 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inhc
  · apply takeCell
    · decide +kernel
    · exact part_inhd
  · apply takeCell
    · decide +kernel
    · exact part_inhe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inhi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inhl
  · apply takeCell
    · decide +kernel
    · exact part_inhm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_inic : scan (.fork initial deck) 14 f_inic 4 2938 9382 = true := by decide +kernel
theorem part_inid : scan (.fork initial deck) 14 f_inid 4 3938 9383 = true := by decide +kernel
theorem part_inie : scan (.fork initial deck) 14 f_inie 4 4938 9384 = true := by decide +kernel
theorem part_inig : scan (.fork initial deck) 14 f_inig 4 6938 9386 = true := by decide +kernel
theorem part_inii : scan (.fork initial deck) 14 f_inii 4 8938 9388 = true := by decide +kernel
theorem part_inikh : scan (.fork initial deck) 13 f_inikh 5 80938 93907 = true := by decide +kernel
theorem part_iniki : scan (.fork initial deck) 13 f_iniki 5 90938 93908 = true := by decide +kernel
theorem part_inikn : scan (.fork initial deck) 13 f_inikn 5 140938 93913 = true := by decide +kernel
theorem part_iniko : scan (.fork initial deck) 13 f_iniko 5 150938 93914 = true := by decide +kernel
theorem part_inik : scan (.fork initial deck) 14 f_inik 4 10938 9390 = true := by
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
    · exact part_inikh
  · apply takeCell
    · decide +kernel
    · exact part_iniki
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inikn
  · apply takeCell
    · decide +kernel
    · exact part_iniko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_inil : scan (.fork initial deck) 14 f_inil 4 11938 9391 = true := by decide +kernel
theorem part_ini : scan (.fork initial deck) 15 f_ini 3 938 938 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inic
  · apply takeCell
    · decide +kernel
    · exact part_inid
  · apply takeCell
    · decide +kernel
    · exact part_inie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inik
  · apply takeCell
    · decide +kernel
    · exact part_inil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_inj : scan (.fork initial deck) 15 f_inj 3 1038 939 = true := by decide +kernel
theorem part_ink : scan (.fork initial deck) 15 f_ink 3 1138 940 = true := by decide +kernel
theorem part_inlh : scan (.fork initial deck) 14 f_inlh 4 8238 9417 = true := by decide +kernel
theorem part_inlk : scan (.fork initial deck) 14 f_inlk 4 11238 9420 = true := by decide +kernel
theorem part_inll : scan (.fork initial deck) 14 f_inll 4 12238 9421 = true := by decide +kernel
theorem part_inlm : scan (.fork initial deck) 14 f_inlm 4 13238 9422 = true := by decide +kernel
theorem part_inln : scan (.fork initial deck) 14 f_inln 4 14238 9423 = true := by decide +kernel
theorem part_inlo : scan (.fork initial deck) 14 f_inlo 4 15238 9424 = true := by decide +kernel
theorem part_inl : scan (.fork initial deck) 15 f_inl 3 1238 941 = true := by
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
    · exact part_inlh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inlk
  · apply takeCell
    · decide +kernel
    · exact part_inll
  · apply takeCell
    · decide +kernel
    · exact part_inlm
  · apply takeCell
    · decide +kernel
    · exact part_inln
  · apply takeCell
    · decide +kernel
    · exact part_inlo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_inm : scan (.fork initial deck) 15 f_inm 3 1338 942 = true := by decide +kernel
theorem part_inn : scan (.fork initial deck) 15 f_inn 3 1438 943 = true := by decide +kernel
theorem part_ino : scan (.fork initial deck) 15 f_ino 3 1538 944 = true := by decide +kernel
theorem part_inp : scan (.fork initial deck) 15 f_inp 3 1638 945 = true := by decide +kernel
theorem part_in : scan (.fork initial deck) 16 f_in 2 138 93 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_inb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ind
  · apply takeCell
    · decide +kernel
    · exact part_ine
  · apply takeCell
    · decide +kernel
    · exact part_inf
  · apply takeCell
    · decide +kernel
    · exact part_ing
  · apply takeCell
    · decide +kernel
    · exact part_inh
  · apply takeCell
    · decide +kernel
    · exact part_ini
  · apply takeCell
    · decide +kernel
    · exact part_inj
  · apply takeCell
    · decide +kernel
    · exact part_ink
  · apply takeCell
    · decide +kernel
    · exact part_inl
  · apply takeCell
    · decide +kernel
    · exact part_inm
  · apply takeCell
    · decide +kernel
    · exact part_inn
  · apply takeCell
    · decide +kernel
    · exact part_ino
  · apply takeCell
    · decide +kernel
    · exact part_inp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iof : scan (.fork initial deck) 15 f_iof 3 648 945 = true := by decide +kernel
theorem part_iog : scan (.fork initial deck) 15 f_iog 3 748 946 = true := by decide +kernel
theorem part_ioh : scan (.fork initial deck) 15 f_ioh 3 848 947 = true := by decide +kernel
theorem part_ioi : scan (.fork initial deck) 15 f_ioi 3 948 948 = true := by decide +kernel
theorem part_ioj : scan (.fork initial deck) 15 f_ioj 3 1048 949 = true := by decide +kernel
theorem part_iok : scan (.fork initial deck) 15 f_iok 3 1148 950 = true := by decide +kernel
theorem part_iol : scan (.fork initial deck) 15 f_iol 3 1248 951 = true := by decide +kernel
theorem part_iomf : scan (.fork initial deck) 14 f_iomf 4 6348 9525 = true := by decide +kernel
theorem part_iomk : scan (.fork initial deck) 14 f_iomk 4 11348 9530 = true := by decide +kernel
theorem part_iommh : scan (.fork initial deck) 13 f_iommh 5 83348 95327 = true := by decide +kernel
theorem part_iommo : scan (.fork initial deck) 13 f_iommo 5 153348 95334 = true := by decide +kernel
theorem part_iomm : scan (.fork initial deck) 14 f_iomm 4 13348 9532 = true := by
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
    · exact part_iommh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iommo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iomn : scan (.fork initial deck) 14 f_iomn 4 14348 9533 = true := by decide +kernel
theorem part_iomo : scan (.fork initial deck) 14 f_iomo 4 15348 9534 = true := by decide +kernel
theorem part_iom : scan (.fork initial deck) 15 f_iom 3 1348 952 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iomf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iomk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iomm
  · apply takeCell
    · decide +kernel
    · exact part_iomn
  · apply takeCell
    · decide +kernel
    · exact part_iomo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ionj : scan (.fork initial deck) 14 f_ionj 4 10448 9539 = true := by decide +kernel
theorem part_ionk : scan (.fork initial deck) 14 f_ionk 4 11448 9540 = true := by decide +kernel
theorem part_ionl : scan (.fork initial deck) 14 f_ionl 4 12448 9541 = true := by decide +kernel
theorem part_ionm : scan (.fork initial deck) 14 f_ionm 4 13448 9542 = true := by decide +kernel
theorem part_ionq : scan (.fork initial deck) 14 f_ionq 4 17448 9546 = true := by decide +kernel
theorem part_ion : scan (.fork initial deck) 15 f_ion 3 1448 953 = true := by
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
    · exact part_ionj
  · apply takeCell
    · decide +kernel
    · exact part_ionk
  · apply takeCell
    · decide +kernel
    · exact part_ionl
  · apply takeCell
    · decide +kernel
    · exact part_ionm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ionq
  · decide +kernel
  · decide +kernel

theorem part_iook : scan (.fork initial deck) 14 f_iook 4 11548 9550 = true := by decide +kernel
theorem part_iool : scan (.fork initial deck) 14 f_iool 4 12548 9551 = true := by decide +kernel
theorem part_ioon : scan (.fork initial deck) 14 f_ioon 4 14548 9553 = true := by decide +kernel
theorem part_iooo : scan (.fork initial deck) 14 f_iooo 4 15548 9554 = true := by decide +kernel
theorem part_ioop : scan (.fork initial deck) 14 f_ioop 4 16548 9555 = true := by decide +kernel
theorem part_iooq : scan (.fork initial deck) 14 f_iooq 4 17548 9556 = true := by decide +kernel
theorem part_ioor : scan (.fork initial deck) 14 f_ioor 4 18548 9557 = true := by decide +kernel
theorem part_ioos : scan (.fork initial deck) 14 f_ioos 4 19548 9558 = true := by decide +kernel
theorem part_ioo : scan (.fork initial deck) 15 f_ioo 3 1548 954 = true := by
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
    · exact part_iook
  · apply takeCell
    · decide +kernel
    · exact part_iool
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ioon
  · apply takeCell
    · decide +kernel
    · exact part_iooo
  · apply takeCell
    · decide +kernel
    · exact part_ioop
  · apply takeCell
    · decide +kernel
    · exact part_iooq
  · apply takeCell
    · decide +kernel
    · exact part_ioor
  · apply takeCell
    · decide +kernel
    · exact part_ioos

theorem part_iopj : scan (.fork initial deck) 14 f_iopj 4 10648 9559 = true := by decide +kernel
theorem part_iopk : scan (.fork initial deck) 14 f_iopk 4 11648 9560 = true := by decide +kernel
theorem part_iopm : scan (.fork initial deck) 14 f_iopm 4 13648 9562 = true := by decide +kernel
theorem part_iop : scan (.fork initial deck) 15 f_iop 3 1648 955 = true := by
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
    · exact part_iopj
  · apply takeCell
    · decide +kernel
    · exact part_iopk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iopm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ioq : scan (.fork initial deck) 15 f_ioq 3 1748 956 = true := by decide +kernel
theorem part_ios : scan (.fork initial deck) 15 f_ios 3 1948 958 = true := by decide +kernel
theorem part_io : scan (.fork initial deck) 16 f_io 2 148 94 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iof
  · apply takeCell
    · decide +kernel
    · exact part_iog
  · apply takeCell
    · decide +kernel
    · exact part_ioh
  · apply takeCell
    · decide +kernel
    · exact part_ioi
  · apply takeCell
    · decide +kernel
    · exact part_ioj
  · apply takeCell
    · decide +kernel
    · exact part_iok
  · apply takeCell
    · decide +kernel
    · exact part_iol
  · apply takeCell
    · decide +kernel
    · exact part_iom
  · apply takeCell
    · decide +kernel
    · exact part_ion
  · apply takeCell
    · decide +kernel
    · exact part_ioo
  · apply takeCell
    · decide +kernel
    · exact part_iop
  · apply takeCell
    · decide +kernel
    · exact part_ioq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ios

theorem part_ipg : scan (.fork initial deck) 15 f_ipg 3 758 956 = true := by decide +kernel
theorem part_iph : scan (.fork initial deck) 15 f_iph 3 858 957 = true := by decide +kernel
theorem part_ipi : scan (.fork initial deck) 15 f_ipi 3 958 958 = true := by decide +kernel
theorem part_ipj : scan (.fork initial deck) 15 f_ipj 3 1058 959 = true := by decide +kernel
theorem part_ipk : scan (.fork initial deck) 15 f_ipk 3 1158 960 = true := by decide +kernel
theorem part_iplf : scan (.fork initial deck) 14 f_iplf 4 6258 9615 = true := by decide +kernel
theorem part_ipli : scan (.fork initial deck) 14 f_ipli 4 9258 9618 = true := by decide +kernel
theorem part_iplk : scan (.fork initial deck) 14 f_iplk 4 11258 9620 = true := by decide +kernel
theorem part_iplm : scan (.fork initial deck) 14 f_iplm 4 13258 9622 = true := by decide +kernel
theorem part_ipln : scan (.fork initial deck) 14 f_ipln 4 14258 9623 = true := by decide +kernel
theorem part_ipl : scan (.fork initial deck) 15 f_ipl 3 1258 961 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iplf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ipli
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iplk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iplm
  · apply takeCell
    · decide +kernel
    · exact part_ipln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ipm : scan (.fork initial deck) 15 f_ipm 3 1358 962 = true := by decide +kernel
theorem part_ipn : scan (.fork initial deck) 15 f_ipn 3 1458 963 = true := by decide +kernel
theorem part_ipo : scan (.fork initial deck) 15 f_ipo 3 1558 964 = true := by decide +kernel
theorem part_ipp : scan (.fork initial deck) 15 f_ipp 3 1658 965 = true := by decide +kernel
theorem part_ipq : scan (.fork initial deck) 15 f_ipq 3 1758 966 = true := by decide +kernel
theorem part_ipr : scan (.fork initial deck) 15 f_ipr 3 1858 967 = true := by decide +kernel
theorem part_ip : scan (.fork initial deck) 16 f_ip 2 158 95 = true := by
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
    · exact part_ipg
  · apply takeCell
    · decide +kernel
    · exact part_iph
  · apply takeCell
    · decide +kernel
    · exact part_ipi
  · apply takeCell
    · decide +kernel
    · exact part_ipj
  · apply takeCell
    · decide +kernel
    · exact part_ipk
  · apply takeCell
    · decide +kernel
    · exact part_ipl
  · apply takeCell
    · decide +kernel
    · exact part_ipm
  · apply takeCell
    · decide +kernel
    · exact part_ipn
  · apply takeCell
    · decide +kernel
    · exact part_ipo
  · apply takeCell
    · decide +kernel
    · exact part_ipp
  · apply takeCell
    · decide +kernel
    · exact part_ipq
  · apply takeCell
    · decide +kernel
    · exact part_ipr
  · decide +kernel

theorem part_iqa : scan (.fork initial deck) 15 f_iqa 3 168 960 = true := by decide +kernel
theorem part_iqg : scan (.fork initial deck) 15 f_iqg 3 768 966 = true := by decide +kernel
theorem part_iqia : scan (.fork initial deck) 14 f_iqia 4 968 9680 = true := by decide +kernel
theorem part_iqig : scan (.fork initial deck) 14 f_iqig 4 6968 9686 = true := by decide +kernel
theorem part_iqii : scan (.fork initial deck) 14 f_iqii 4 8968 9688 = true := by decide +kernel
theorem part_iqij : scan (.fork initial deck) 14 f_iqij 4 9968 9689 = true := by decide +kernel
theorem part_iqik : scan (.fork initial deck) 14 f_iqik 4 10968 9690 = true := by decide +kernel
theorem part_iqi : scan (.fork initial deck) 15 f_iqi 3 968 968 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iqia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqii
  · apply takeCell
    · decide +kernel
    · exact part_iqij
  · apply takeCell
    · decide +kernel
    · exact part_iqik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iqjc : scan (.fork initial deck) 14 f_iqjc 4 3068 9692 = true := by decide +kernel
theorem part_iqjd : scan (.fork initial deck) 14 f_iqjd 4 4068 9693 = true := by decide +kernel
theorem part_iqjg : scan (.fork initial deck) 14 f_iqjg 4 7068 9696 = true := by decide +kernel
theorem part_iqjhnl : scan (.fork initial deck) 12 f_iqjhnl 6 1238068 969841 = true := by decide +kernel
theorem part_iqjhno : scan (.fork initial deck) 12 f_iqjhno 6 1538068 969844 = true := by decide +kernel
theorem part_iqjhn : scan (.fork initial deck) 13 f_iqjhn 5 138068 96983 = true := by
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
    · exact part_iqjhnl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqjhno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iqjh : scan (.fork initial deck) 14 f_iqjh 4 8068 9697 = true := by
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
    · exact part_iqjhn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iqj : scan (.fork initial deck) 15 f_iqj 3 1068 969 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqjc
  · apply takeCell
    · decide +kernel
    · exact part_iqjd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqjg
  · apply takeCell
    · decide +kernel
    · exact part_iqjh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iqk : scan (.fork initial deck) 15 f_iqk 3 1168 970 = true := by decide +kernel
theorem part_iql : scan (.fork initial deck) 15 f_iql 3 1268 971 = true := by decide +kernel
theorem part_iqm : scan (.fork initial deck) 15 f_iqm 3 1368 972 = true := by decide +kernel
theorem part_iqn : scan (.fork initial deck) 15 f_iqn 3 1468 973 = true := by decide +kernel
theorem part_iqo : scan (.fork initial deck) 15 f_iqo 3 1568 974 = true := by decide +kernel
theorem part_iqpk : scan (.fork initial deck) 14 f_iqpk 4 11668 9760 = true := by decide +kernel
theorem part_iqpl : scan (.fork initial deck) 14 f_iqpl 4 12668 9761 = true := by decide +kernel
theorem part_iqp : scan (.fork initial deck) 15 f_iqp 3 1668 975 = true := by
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
    · exact part_iqpk
  · apply takeCell
    · decide +kernel
    · exact part_iqpl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iqq : scan (.fork initial deck) 15 f_iqq 3 1768 976 = true := by decide +kernel
theorem part_iqr : scan (.fork initial deck) 15 f_iqr 3 1868 977 = true := by decide +kernel
theorem part_iqs : scan (.fork initial deck) 15 f_iqs 3 1968 978 = true := by decide +kernel
theorem part_iq : scan (.fork initial deck) 16 f_iq 2 168 96 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_iqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_iqi
  · apply takeCell
    · decide +kernel
    · exact part_iqj
  · apply takeCell
    · decide +kernel
    · exact part_iqk
  · apply takeCell
    · decide +kernel
    · exact part_iql
  · apply takeCell
    · decide +kernel
    · exact part_iqm
  · apply takeCell
    · decide +kernel
    · exact part_iqn
  · apply takeCell
    · decide +kernel
    · exact part_iqo
  · apply takeCell
    · decide +kernel
    · exact part_iqp
  · apply takeCell
    · decide +kernel
    · exact part_iqq
  · apply takeCell
    · decide +kernel
    · exact part_iqr
  · apply takeCell
    · decide +kernel
    · exact part_iqs

theorem part_ira : scan (.fork initial deck) 15 f_ira 3 178 970 = true := by decide +kernel
theorem part_irbd : scan (.fork initial deck) 14 f_irbd 4 3278 9713 = true := by decide +kernel
theorem part_irbg : scan (.fork initial deck) 14 f_irbg 4 6278 9716 = true := by decide +kernel
theorem part_irb : scan (.fork initial deck) 15 f_irb 3 278 971 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irbd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irbg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ire : scan (.fork initial deck) 15 f_ire 3 578 974 = true := by decide +kernel
theorem part_irff : scan (.fork initial deck) 14 f_irff 4 5678 9755 = true := by decide +kernel
theorem part_irfj : scan (.fork initial deck) 14 f_irfj 4 9678 9759 = true := by decide +kernel
theorem part_irfm : scan (.fork initial deck) 14 f_irfm 4 12678 9762 = true := by decide +kernel
theorem part_irfn : scan (.fork initial deck) 14 f_irfn 4 13678 9763 = true := by decide +kernel
theorem part_irfo : scan (.fork initial deck) 14 f_irfo 4 14678 9764 = true := by decide +kernel
theorem part_irfr : scan (.fork initial deck) 14 f_irfr 4 17678 9767 = true := by decide +kernel
theorem part_irf : scan (.fork initial deck) 15 f_irf 3 678 975 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irff
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irfj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irfm
  · apply takeCell
    · decide +kernel
    · exact part_irfn
  · apply takeCell
    · decide +kernel
    · exact part_irfo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irfr
  · decide +kernel

theorem part_irg : scan (.fork initial deck) 15 f_irg 3 778 976 = true := by decide +kernel
theorem part_irh : scan (.fork initial deck) 15 f_irh 3 878 977 = true := by decide +kernel
theorem part_iri : scan (.fork initial deck) 15 f_iri 3 978 978 = true := by decide +kernel
theorem part_irn : scan (.fork initial deck) 15 f_irn 3 1478 983 = true := by decide +kernel
theorem part_iro : scan (.fork initial deck) 15 f_iro 3 1578 984 = true := by decide +kernel
theorem part_irp : scan (.fork initial deck) 15 f_irp 3 1678 985 = true := by decide +kernel
theorem part_irq : scan (.fork initial deck) 15 f_irq 3 1778 986 = true := by decide +kernel
theorem part_irr : scan (.fork initial deck) 15 f_irr 3 1878 987 = true := by decide +kernel
theorem part_ir : scan (.fork initial deck) 16 f_ir 2 178 97 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ira
  · apply takeCell
    · decide +kernel
    · exact part_irb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ire
  · apply takeCell
    · decide +kernel
    · exact part_irf
  · apply takeCell
    · decide +kernel
    · exact part_irg
  · apply takeCell
    · decide +kernel
    · exact part_irh
  · apply takeCell
    · decide +kernel
    · exact part_iri
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_irn
  · apply takeCell
    · decide +kernel
    · exact part_iro
  · apply takeCell
    · decide +kernel
    · exact part_irp
  · apply takeCell
    · decide +kernel
    · exact part_irq
  · apply takeCell
    · decide +kernel
    · exact part_irr
  · decide +kernel

theorem part_isa : scan (.fork initial deck) 15 f_isa 3 188 980 = true := by decide +kernel
theorem part_isb : scan (.fork initial deck) 15 f_isb 3 288 981 = true := by decide +kernel
theorem part_isc : scan (.fork initial deck) 15 f_isc 3 388 982 = true := by decide +kernel
theorem part_isd : scan (.fork initial deck) 15 f_isd 3 488 983 = true := by decide +kernel
theorem part_ise : scan (.fork initial deck) 15 f_ise 3 588 984 = true := by decide +kernel
theorem part_ish : scan (.fork initial deck) 15 f_ish 3 888 987 = true := by decide +kernel
theorem part_isi : scan (.fork initial deck) 15 f_isi 3 988 988 = true := by decide +kernel
theorem part_isk : scan (.fork initial deck) 15 f_isk 3 1188 990 = true := by decide +kernel
theorem part_ism : scan (.fork initial deck) 15 f_ism 3 1388 992 = true := by decide +kernel
theorem part_isnb : scan (.fork initial deck) 14 f_isnb 4 2488 9931 = true := by decide +kernel
theorem part_isn : scan (.fork initial deck) 15 f_isn 3 1488 993 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_isog : scan (.fork initial deck) 14 f_isog 4 7588 9946 = true := by decide +kernel
theorem part_isoh : scan (.fork initial deck) 14 f_isoh 4 8588 9947 = true := by decide +kernel
theorem part_isoi : scan (.fork initial deck) 14 f_isoi 4 9588 9948 = true := by decide +kernel
theorem part_isok : scan (.fork initial deck) 14 f_isok 4 11588 9950 = true := by decide +kernel
theorem part_isom : scan (.fork initial deck) 14 f_isom 4 13588 9952 = true := by decide +kernel
theorem part_isop : scan (.fork initial deck) 14 f_isop 4 16588 9955 = true := by decide +kernel
theorem part_isoq : scan (.fork initial deck) 14 f_isoq 4 17588 9956 = true := by decide +kernel
theorem part_isordc : scan (.fork initial deck) 12 f_isordc 6 248588 995732 = true := by decide +kernel
theorem part_isordd : scan (.fork initial deck) 12 f_isordd 6 348588 995733 = true := by decide +kernel
theorem part_isord : scan (.fork initial deck) 13 f_isord 5 48588 99573 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isordc
  · apply takeCell
    · decide +kernel
    · exact part_isordd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_isor : scan (.fork initial deck) 14 f_isor 4 18588 9957 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isord
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_iso : scan (.fork initial deck) 15 f_iso 3 1588 994 = true := by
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
    · exact part_isog
  · apply takeCell
    · decide +kernel
    · exact part_isoh
  · apply takeCell
    · decide +kernel
    · exact part_isoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isom
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isop
  · apply takeCell
    · decide +kernel
    · exact part_isoq
  · apply takeCell
    · decide +kernel
    · exact part_isor
  · decide +kernel

theorem part_isq : scan (.fork initial deck) 15 f_isq 3 1788 996 = true := by decide +kernel
theorem part_is : scan (.fork initial deck) 16 f_is 2 188 98 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_isa
  · apply takeCell
    · decide +kernel
    · exact part_isb
  · apply takeCell
    · decide +kernel
    · exact part_isc
  · apply takeCell
    · decide +kernel
    · exact part_isd
  · apply takeCell
    · decide +kernel
    · exact part_ise
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ish
  · apply takeCell
    · decide +kernel
    · exact part_isi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ism
  · apply takeCell
    · decide +kernel
    · exact part_isn
  · apply takeCell
    · decide +kernel
    · exact part_iso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_isq
  · decide +kernel
  · decide +kernel

theorem part_i : scan (.fork initial deck) 17 f_i 1 8 8 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ia
  · apply takeCell
    · decide +kernel
    · exact part_ib
  · apply takeCell
    · decide +kernel
    · exact part_ic
  · apply takeCell
    · decide +kernel
    · exact part_id
  · apply takeCell
    · decide +kernel
    · exact part_ie
  · apply takeCell
    · decide +kernel
    · exact part_if
  · apply takeCell
    · decide +kernel
    · exact part_ig
  · apply takeCell
    · decide +kernel
    · exact part_ih
  · apply takeCell
    · decide +kernel
    · exact part_ii
  · apply takeCell
    · decide +kernel
    · exact part_ij
  · apply takeCell
    · decide +kernel
    · exact part_ik
  · apply takeCell
    · decide +kernel
    · exact part_il
  · apply takeCell
    · decide +kernel
    · exact part_im
  · apply takeCell
    · decide +kernel
    · exact part_in
  · apply takeCell
    · decide +kernel
    · exact part_io
  · apply takeCell
    · decide +kernel
    · exact part_ip
  · apply takeCell
    · decide +kernel
    · exact part_iq
  · apply takeCell
    · decide +kernel
    · exact part_ir
  · apply takeCell
    · decide +kernel
    · exact part_is

end FourPhase.Prefix.Exacts
