import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_saa : scan (.fork initial deck) 15 f_saa 3 18 1800 = true := by decide +kernel
theorem part_sac : scan (.fork initial deck) 15 f_sac 3 218 1802 = true := by decide +kernel
theorem part_sae : scan (.fork initial deck) 15 f_sae 3 418 1804 = true := by decide +kernel
theorem part_saf : scan (.fork initial deck) 15 f_saf 3 518 1805 = true := by decide +kernel
theorem part_sag : scan (.fork initial deck) 15 f_sag 3 618 1806 = true := by decide +kernel
theorem part_sak : scan (.fork initial deck) 15 f_sak 3 1018 1810 = true := by decide +kernel
theorem part_sal : scan (.fork initial deck) 15 f_sal 3 1118 1811 = true := by decide +kernel
theorem part_sam : scan (.fork initial deck) 15 f_sam 3 1218 1812 = true := by decide +kernel
theorem part_san : scan (.fork initial deck) 15 f_san 3 1318 1813 = true := by decide +kernel
theorem part_sao : scan (.fork initial deck) 15 f_sao 3 1418 1814 = true := by decide +kernel
theorem part_saq : scan (.fork initial deck) 15 f_saq 3 1618 1816 = true := by decide +kernel
theorem part_sar : scan (.fork initial deck) 15 f_sar 3 1718 1817 = true := by decide +kernel
theorem part_sas : scan (.fork initial deck) 15 f_sas 3 1818 1818 = true := by decide +kernel
theorem part_sa : scan (.fork initial deck) 16 f_sa 2 18 180 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_saa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sae
  · apply takeCell
    · decide +kernel
    · exact part_saf
  · apply takeCell
    · decide +kernel
    · exact part_sag
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sak
  · apply takeCell
    · decide +kernel
    · exact part_sal
  · apply takeCell
    · decide +kernel
    · exact part_sam
  · apply takeCell
    · decide +kernel
    · exact part_san
  · apply takeCell
    · decide +kernel
    · exact part_sao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_saq
  · apply takeCell
    · decide +kernel
    · exact part_sar
  · apply takeCell
    · decide +kernel
    · exact part_sas

theorem part_sba : scan (.fork initial deck) 15 f_sba 3 28 1810 = true := by decide +kernel
theorem part_sbb : scan (.fork initial deck) 15 f_sbb 3 128 1811 = true := by decide +kernel
theorem part_sbg : scan (.fork initial deck) 15 f_sbg 3 628 1816 = true := by decide +kernel
theorem part_sbi : scan (.fork initial deck) 15 f_sbi 3 828 1818 = true := by decide +kernel
theorem part_sbj : scan (.fork initial deck) 15 f_sbj 3 928 1819 = true := by decide +kernel
theorem part_sbm : scan (.fork initial deck) 15 f_sbm 3 1228 1822 = true := by decide +kernel
theorem part_sbp : scan (.fork initial deck) 15 f_sbp 3 1528 1825 = true := by decide +kernel
theorem part_sbr : scan (.fork initial deck) 15 f_sbr 3 1728 1827 = true := by decide +kernel
theorem part_sb : scan (.fork initial deck) 16 f_sb 2 28 181 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sba
  · apply takeCell
    · decide +kernel
    · exact part_sbb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sbg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sbi
  · apply takeCell
    · decide +kernel
    · exact part_sbj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sbm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sbp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sbr
  · decide +kernel

theorem part_scc : scan (.fork initial deck) 15 f_scc 3 238 1822 = true := by decide +kernel
theorem part_scd : scan (.fork initial deck) 15 f_scd 3 338 1823 = true := by decide +kernel
theorem part_scek : scan (.fork initial deck) 14 f_scek 4 10438 18250 = true := by decide +kernel
theorem part_scem : scan (.fork initial deck) 14 f_scem 4 12438 18252 = true := by decide +kernel
theorem part_sceq : scan (.fork initial deck) 14 f_sceq 4 16438 18256 = true := by decide +kernel
theorem part_sces : scan (.fork initial deck) 14 f_sces 4 18438 18258 = true := by decide +kernel
theorem part_sce : scan (.fork initial deck) 15 f_sce 3 438 1824 = true := by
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
    · exact part_scek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_scem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sceq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sces

theorem part_scf : scan (.fork initial deck) 15 f_scf 3 538 1825 = true := by decide +kernel
theorem part_scl : scan (.fork initial deck) 15 f_scl 3 1138 1831 = true := by decide +kernel
theorem part_scm : scan (.fork initial deck) 15 f_scm 3 1238 1832 = true := by decide +kernel
theorem part_scn : scan (.fork initial deck) 15 f_scn 3 1338 1833 = true := by decide +kernel
theorem part_sco : scan (.fork initial deck) 15 f_sco 3 1438 1834 = true := by decide +kernel
theorem part_scq : scan (.fork initial deck) 15 f_scq 3 1638 1836 = true := by decide +kernel
theorem part_scs : scan (.fork initial deck) 15 f_scs 3 1838 1838 = true := by decide +kernel
theorem part_sc : scan (.fork initial deck) 16 f_sc 2 38 182 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_scc
  · apply takeCell
    · decide +kernel
    · exact part_scd
  · apply takeCell
    · decide +kernel
    · exact part_sce
  · apply takeCell
    · decide +kernel
    · exact part_scf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_scl
  · apply takeCell
    · decide +kernel
    · exact part_scm
  · apply takeCell
    · decide +kernel
    · exact part_scn
  · apply takeCell
    · decide +kernel
    · exact part_sco
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_scq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_scs

theorem part_sda : scan (.fork initial deck) 15 f_sda 3 48 1830 = true := by decide +kernel
theorem part_sdb : scan (.fork initial deck) 15 f_sdb 3 148 1831 = true := by decide +kernel
theorem part_sdc : scan (.fork initial deck) 15 f_sdc 3 248 1832 = true := by decide +kernel
theorem part_sde : scan (.fork initial deck) 15 f_sde 3 448 1834 = true := by decide +kernel
theorem part_sdfa : scan (.fork initial deck) 14 f_sdfa 4 548 18350 = true := by decide +kernel
theorem part_sdfb : scan (.fork initial deck) 14 f_sdfb 4 1548 18351 = true := by decide +kernel
theorem part_sdfg : scan (.fork initial deck) 14 f_sdfg 4 6548 18356 = true := by decide +kernel
theorem part_sdfje : scan (.fork initial deck) 13 f_sdfje 5 49548 183594 = true := by decide +kernel
theorem part_sdfjh : scan (.fork initial deck) 13 f_sdfjh 5 79548 183597 = true := by decide +kernel
theorem part_sdfji : scan (.fork initial deck) 13 f_sdfji 5 89548 183598 = true := by decide +kernel
theorem part_sdfjp : scan (.fork initial deck) 13 f_sdfjp 5 159548 183605 = true := by decide +kernel
theorem part_sdfjq : scan (.fork initial deck) 13 f_sdfjq 5 169548 183606 = true := by decide +kernel
theorem part_sdfjr : scan (.fork initial deck) 13 f_sdfjr 5 179548 183607 = true := by decide +kernel
theorem part_sdfj : scan (.fork initial deck) 14 f_sdfj 4 9548 18359 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdfje
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdfjh
  · apply takeCell
    · decide +kernel
    · exact part_sdfji
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdfjp
  · apply takeCell
    · decide +kernel
    · exact part_sdfjq
  · apply takeCell
    · decide +kernel
    · exact part_sdfjr
  · decide +kernel

theorem part_sdfk : scan (.fork initial deck) 14 f_sdfk 4 10548 18360 = true := by decide +kernel
theorem part_sdfs : scan (.fork initial deck) 14 f_sdfs 4 18548 18368 = true := by decide +kernel
theorem part_sdf : scan (.fork initial deck) 15 f_sdf 3 548 1835 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sdfa
  · apply takeCell
    · decide +kernel
    · exact part_sdfb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdfj
  · apply takeCell
    · decide +kernel
    · exact part_sdfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdfs

theorem part_sdgd : scan (.fork initial deck) 14 f_sdgd 4 3648 18363 = true := by decide +kernel
theorem part_sdge : scan (.fork initial deck) 14 f_sdge 4 4648 18364 = true := by decide +kernel
theorem part_sdgh : scan (.fork initial deck) 14 f_sdgh 4 7648 18367 = true := by decide +kernel
theorem part_sdgj : scan (.fork initial deck) 14 f_sdgj 4 9648 18369 = true := by decide +kernel
theorem part_sdg : scan (.fork initial deck) 15 f_sdg 3 648 1836 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdgd
  · apply takeCell
    · decide +kernel
    · exact part_sdge
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdgh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdgj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_sdh : scan (.fork initial deck) 15 f_sdh 3 748 1837 = true := by decide +kernel
theorem part_sdj : scan (.fork initial deck) 15 f_sdj 3 948 1839 = true := by decide +kernel
theorem part_sdo : scan (.fork initial deck) 15 f_sdo 3 1448 1844 = true := by decide +kernel
theorem part_sdp : scan (.fork initial deck) 15 f_sdp 3 1548 1845 = true := by decide +kernel
theorem part_sdq : scan (.fork initial deck) 15 f_sdq 3 1648 1846 = true := by decide +kernel
theorem part_sdr : scan (.fork initial deck) 15 f_sdr 3 1748 1847 = true := by decide +kernel
theorem part_sd : scan (.fork initial deck) 16 f_sd 2 48 183 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sda
  · apply takeCell
    · decide +kernel
    · exact part_sdb
  · apply takeCell
    · decide +kernel
    · exact part_sdc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sde
  · apply takeCell
    · decide +kernel
    · exact part_sdf
  · apply takeCell
    · decide +kernel
    · exact part_sdg
  · apply takeCell
    · decide +kernel
    · exact part_sdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sdo
  · apply takeCell
    · decide +kernel
    · exact part_sdp
  · apply takeCell
    · decide +kernel
    · exact part_sdq
  · apply takeCell
    · decide +kernel
    · exact part_sdr
  · decide +kernel

theorem part_seo : scan (.fork initial deck) 15 f_seo 3 1458 1854 = true := by decide +kernel
theorem part_seq : scan (.fork initial deck) 15 f_seq 3 1658 1856 = true := by decide +kernel
theorem part_ses : scan (.fork initial deck) 15 f_ses 3 1858 1858 = true := by decide +kernel
theorem part_se : scan (.fork initial deck) 16 f_se 2 58 184 = true := by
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
    · exact part_seo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_seq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ses

theorem part_sfj : scan (.fork initial deck) 15 f_sfj 3 968 1859 = true := by decide +kernel
theorem part_sfkb : scan (.fork initial deck) 14 f_sfkb 4 2068 18601 = true := by decide +kernel
theorem part_sfkc : scan (.fork initial deck) 14 f_sfkc 4 3068 18602 = true := by decide +kernel
theorem part_sfkj : scan (.fork initial deck) 14 f_sfkj 4 10068 18609 = true := by decide +kernel
theorem part_sfkl : scan (.fork initial deck) 14 f_sfkl 4 12068 18611 = true := by decide +kernel
theorem part_sfko : scan (.fork initial deck) 14 f_sfko 4 15068 18614 = true := by decide +kernel
theorem part_sfks : scan (.fork initial deck) 14 f_sfks 4 19068 18618 = true := by decide +kernel
theorem part_sfk : scan (.fork initial deck) 15 f_sfk 3 1068 1860 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sfkb
  · apply takeCell
    · decide +kernel
    · exact part_sfkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sfkj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sfkl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sfko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sfks

theorem part_sfl : scan (.fork initial deck) 15 f_sfl 3 1168 1861 = true := by decide +kernel
theorem part_sfo : scan (.fork initial deck) 15 f_sfo 3 1468 1864 = true := by decide +kernel
theorem part_sfp : scan (.fork initial deck) 15 f_sfp 3 1568 1865 = true := by decide +kernel
theorem part_sfq : scan (.fork initial deck) 15 f_sfq 3 1668 1866 = true := by decide +kernel
theorem part_sfr : scan (.fork initial deck) 15 f_sfr 3 1768 1867 = true := by decide +kernel
theorem part_sf : scan (.fork initial deck) 16 f_sf 2 68 185 = true := by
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
    · exact part_sfj
  · apply takeCell
    · decide +kernel
    · exact part_sfk
  · apply takeCell
    · decide +kernel
    · exact part_sfl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sfo
  · apply takeCell
    · decide +kernel
    · exact part_sfp
  · apply takeCell
    · decide +kernel
    · exact part_sfq
  · apply takeCell
    · decide +kernel
    · exact part_sfr
  · decide +kernel

theorem part_sgaa : scan (.fork initial deck) 14 f_sgaa 4 78 18600 = true := by decide +kernel
theorem part_sgad : scan (.fork initial deck) 14 f_sgad 4 3078 18603 = true := by decide +kernel
theorem part_sgae : scan (.fork initial deck) 14 f_sgae 4 4078 18604 = true := by decide +kernel
theorem part_sgaf : scan (.fork initial deck) 14 f_sgaf 4 5078 18605 = true := by decide +kernel
theorem part_sgag : scan (.fork initial deck) 14 f_sgag 4 6078 18606 = true := by decide +kernel
theorem part_sgai : scan (.fork initial deck) 14 f_sgai 4 8078 18608 = true := by decide +kernel
theorem part_sgak : scan (.fork initial deck) 14 f_sgak 4 10078 18610 = true := by decide +kernel
theorem part_sga : scan (.fork initial deck) 15 f_sga 3 78 1860 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sgaa
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgad
  · apply takeCell
    · decide +kernel
    · exact part_sgae
  · apply takeCell
    · decide +kernel
    · exact part_sgaf
  · apply takeCell
    · decide +kernel
    · exact part_sgag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_sgc : scan (.fork initial deck) 15 f_sgc 3 278 1862 = true := by decide +kernel
theorem part_sgd : scan (.fork initial deck) 15 f_sgd 3 378 1863 = true := by decide +kernel
theorem part_sge : scan (.fork initial deck) 15 f_sge 3 478 1864 = true := by decide +kernel
theorem part_sgg : scan (.fork initial deck) 15 f_sgg 3 678 1866 = true := by decide +kernel
theorem part_sghd : scan (.fork initial deck) 14 f_sghd 4 3778 18673 = true := by decide +kernel
theorem part_sghg : scan (.fork initial deck) 14 f_sghg 4 6778 18676 = true := by decide +kernel
theorem part_sghh : scan (.fork initial deck) 14 f_sghh 4 7778 18677 = true := by decide +kernel
theorem part_sghl : scan (.fork initial deck) 14 f_sghl 4 11778 18681 = true := by decide +kernel
theorem part_sghm : scan (.fork initial deck) 14 f_sghm 4 12778 18682 = true := by decide +kernel
theorem part_sghp : scan (.fork initial deck) 14 f_sghp 4 15778 18685 = true := by decide +kernel
theorem part_sghq : scan (.fork initial deck) 14 f_sghq 4 16778 18686 = true := by decide +kernel
theorem part_sgh : scan (.fork initial deck) 15 f_sgh 3 778 1867 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sghd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sghg
  · apply takeCell
    · decide +kernel
    · exact part_sghh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sghl
  · apply takeCell
    · decide +kernel
    · exact part_sghm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sghp
  · apply takeCell
    · decide +kernel
    · exact part_sghq
  · decide +kernel
  · decide +kernel

theorem part_sgia : scan (.fork initial deck) 14 f_sgia 4 878 18680 = true := by decide +kernel
theorem part_sgii : scan (.fork initial deck) 14 f_sgii 4 8878 18688 = true := by decide +kernel
theorem part_sgim : scan (.fork initial deck) 14 f_sgim 4 12878 18692 = true := by decide +kernel
theorem part_sgiq : scan (.fork initial deck) 14 f_sgiq 4 16878 18696 = true := by decide +kernel
theorem part_sgis : scan (.fork initial deck) 14 f_sgis 4 18878 18698 = true := by decide +kernel
theorem part_sgi : scan (.fork initial deck) 15 f_sgi 3 878 1868 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sgia
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgiq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgis

theorem part_sgj : scan (.fork initial deck) 15 f_sgj 3 978 1869 = true := by decide +kernel
theorem part_sgl : scan (.fork initial deck) 15 f_sgl 3 1178 1871 = true := by decide +kernel
theorem part_sgma : scan (.fork initial deck) 14 f_sgma 4 1278 18720 = true := by decide +kernel
theorem part_sgmp : scan (.fork initial deck) 14 f_sgmp 4 16278 18735 = true := by decide +kernel
theorem part_sgmq : scan (.fork initial deck) 14 f_sgmq 4 17278 18736 = true := by decide +kernel
theorem part_sgmr : scan (.fork initial deck) 14 f_sgmr 4 18278 18737 = true := by decide +kernel
theorem part_sgm : scan (.fork initial deck) 15 f_sgm 3 1278 1872 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sgma
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_sgmp
  · apply takeCell
    · decide +kernel
    · exact part_sgmq
  · apply takeCell
    · decide +kernel
    · exact part_sgmr
  · decide +kernel

theorem part_sgn : scan (.fork initial deck) 15 f_sgn 3 1378 1873 = true := by decide +kernel
theorem part_sgp : scan (.fork initial deck) 15 f_sgp 3 1578 1875 = true := by decide +kernel
theorem part_sgq : scan (.fork initial deck) 15 f_sgq 3 1678 1876 = true := by decide +kernel
theorem part_sgr : scan (.fork initial deck) 15 f_sgr 3 1778 1877 = true := by decide +kernel
theorem part_sg : scan (.fork initial deck) 16 f_sg 2 78 186 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgc
  · apply takeCell
    · decide +kernel
    · exact part_sgd
  · apply takeCell
    · decide +kernel
    · exact part_sge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgg
  · apply takeCell
    · decide +kernel
    · exact part_sgh
  · apply takeCell
    · decide +kernel
    · exact part_sgi
  · apply takeCell
    · decide +kernel
    · exact part_sgj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgl
  · apply takeCell
    · decide +kernel
    · exact part_sgm
  · apply takeCell
    · decide +kernel
    · exact part_sgn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sgp
  · apply takeCell
    · decide +kernel
    · exact part_sgq
  · apply takeCell
    · decide +kernel
    · exact part_sgr
  · decide +kernel

theorem part_sh : scan (.fork initial deck) 16 f_sh 2 88 187 = true := by decide +kernel
theorem part_sid : scan (.fork initial deck) 15 f_sid 3 398 1883 = true := by decide +kernel
theorem part_sie : scan (.fork initial deck) 15 f_sie 3 498 1884 = true := by decide +kernel
theorem part_sim : scan (.fork initial deck) 15 f_sim 3 1298 1892 = true := by decide +kernel
theorem part_sis : scan (.fork initial deck) 15 f_sis 3 1898 1898 = true := by decide +kernel
theorem part_si : scan (.fork initial deck) 16 f_si 2 98 188 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sid
  · apply takeCell
    · decide +kernel
    · exact part_sie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sis

theorem part_sjg : scan (.fork initial deck) 15 f_sjg 3 708 1896 = true := by decide +kernel
theorem part_sjh : scan (.fork initial deck) 15 f_sjh 3 808 1897 = true := by decide +kernel
theorem part_sji : scan (.fork initial deck) 15 f_sji 3 908 1898 = true := by decide +kernel
theorem part_sjj : scan (.fork initial deck) 15 f_sjj 3 1008 1899 = true := by decide +kernel
theorem part_sjm : scan (.fork initial deck) 15 f_sjm 3 1308 1902 = true := by decide +kernel
theorem part_sjn : scan (.fork initial deck) 15 f_sjn 3 1408 1903 = true := by decide +kernel
theorem part_sjob : scan (.fork initial deck) 14 f_sjob 4 2508 19041 = true := by decide +kernel
theorem part_sjoc : scan (.fork initial deck) 14 f_sjoc 4 3508 19042 = true := by decide +kernel
theorem part_sjod : scan (.fork initial deck) 14 f_sjod 4 4508 19043 = true := by decide +kernel
theorem part_sjoe : scan (.fork initial deck) 14 f_sjoe 4 5508 19044 = true := by decide +kernel
theorem part_sjof : scan (.fork initial deck) 14 f_sjof 4 6508 19045 = true := by decide +kernel
theorem part_sjoj : scan (.fork initial deck) 14 f_sjoj 4 10508 19049 = true := by decide +kernel
theorem part_sjor : scan (.fork initial deck) 14 f_sjor 4 18508 19057 = true := by decide +kernel
theorem part_sjos : scan (.fork initial deck) 14 f_sjos 4 19508 19058 = true := by decide +kernel
theorem part_sjo : scan (.fork initial deck) 15 f_sjo 3 1508 1904 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sjob
  · apply takeCell
    · decide +kernel
    · exact part_sjoc
  · apply takeCell
    · decide +kernel
    · exact part_sjod
  · apply takeCell
    · decide +kernel
    · exact part_sjoe
  · apply takeCell
    · decide +kernel
    · exact part_sjof
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sjoj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sjor
  · apply takeCell
    · decide +kernel
    · exact part_sjos

theorem part_sjp : scan (.fork initial deck) 15 f_sjp 3 1608 1905 = true := by decide +kernel
theorem part_sjq : scan (.fork initial deck) 15 f_sjq 3 1708 1906 = true := by decide +kernel
theorem part_sjr : scan (.fork initial deck) 15 f_sjr 3 1808 1907 = true := by decide +kernel
theorem part_sj : scan (.fork initial deck) 16 f_sj 2 108 189 = true := by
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
    · exact part_sjg
  · apply takeCell
    · decide +kernel
    · exact part_sjh
  · apply takeCell
    · decide +kernel
    · exact part_sji
  · apply takeCell
    · decide +kernel
    · exact part_sjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sjm
  · apply takeCell
    · decide +kernel
    · exact part_sjn
  · apply takeCell
    · decide +kernel
    · exact part_sjo
  · apply takeCell
    · decide +kernel
    · exact part_sjp
  · apply takeCell
    · decide +kernel
    · exact part_sjq
  · apply takeCell
    · decide +kernel
    · exact part_sjr
  · decide +kernel

theorem part_skaa : scan (.fork initial deck) 14 f_skaa 4 118 19000 = true := by decide +kernel
theorem part_skab : scan (.fork initial deck) 14 f_skab 4 1118 19001 = true := by decide +kernel
theorem part_skad : scan (.fork initial deck) 14 f_skad 4 3118 19003 = true := by decide +kernel
theorem part_skae : scan (.fork initial deck) 14 f_skae 4 4118 19004 = true := by decide +kernel
theorem part_skah : scan (.fork initial deck) 14 f_skah 4 7118 19007 = true := by decide +kernel
theorem part_skam : scan (.fork initial deck) 14 f_skam 4 12118 19012 = true := by decide +kernel
theorem part_skaq : scan (.fork initial deck) 14 f_skaq 4 16118 19016 = true := by decide +kernel
theorem part_skas : scan (.fork initial deck) 14 f_skas 4 18118 19018 = true := by decide +kernel
theorem part_ska : scan (.fork initial deck) 15 f_ska 3 118 1900 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_skaa
  · apply takeCell
    · decide +kernel
    · exact part_skab
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skad
  · apply takeCell
    · decide +kernel
    · exact part_skae
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skah
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skas

theorem part_skb : scan (.fork initial deck) 15 f_skb 3 218 1901 = true := by decide +kernel
theorem part_skc : scan (.fork initial deck) 15 f_skc 3 318 1902 = true := by decide +kernel
theorem part_skd : scan (.fork initial deck) 15 f_skd 3 418 1903 = true := by decide +kernel
theorem part_ske : scan (.fork initial deck) 15 f_ske 3 518 1904 = true := by decide +kernel
theorem part_ski : scan (.fork initial deck) 15 f_ski 3 918 1908 = true := by decide +kernel
theorem part_skke : scan (.fork initial deck) 14 f_skke 4 5118 19104 = true := by decide +kernel
theorem part_skkk : scan (.fork initial deck) 14 f_skkk 4 11118 19110 = true := by decide +kernel
theorem part_skkl : scan (.fork initial deck) 14 f_skkl 4 12118 19111 = true := by decide +kernel
theorem part_skkm : scan (.fork initial deck) 14 f_skkm 4 13118 19112 = true := by decide +kernel
theorem part_skkn : scan (.fork initial deck) 14 f_skkn 4 14118 19113 = true := by decide +kernel
theorem part_skkq : scan (.fork initial deck) 14 f_skkq 4 17118 19116 = true := by decide +kernel
theorem part_skks : scan (.fork initial deck) 14 f_skks 4 19118 19118 = true := by decide +kernel
theorem part_skk : scan (.fork initial deck) 15 f_skk 3 1118 1910 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skkk
  · apply takeCell
    · decide +kernel
    · exact part_skkl
  · apply takeCell
    · decide +kernel
    · exact part_skkm
  · apply takeCell
    · decide +kernel
    · exact part_skkn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skkq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skks

theorem part_skl : scan (.fork initial deck) 15 f_skl 3 1218 1911 = true := by decide +kernel
theorem part_skmd : scan (.fork initial deck) 14 f_skmd 4 4318 19123 = true := by decide +kernel
theorem part_skml : scan (.fork initial deck) 14 f_skml 4 12318 19131 = true := by decide +kernel
theorem part_skmm : scan (.fork initial deck) 14 f_skmm 4 13318 19132 = true := by decide +kernel
theorem part_skmn : scan (.fork initial deck) 14 f_skmn 4 14318 19133 = true := by decide +kernel
theorem part_skmo : scan (.fork initial deck) 14 f_skmo 4 15318 19134 = true := by decide +kernel
theorem part_skm : scan (.fork initial deck) 15 f_skm 3 1318 1912 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skmd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skml
  · apply takeCell
    · decide +kernel
    · exact part_skmm
  · apply takeCell
    · decide +kernel
    · exact part_skmn
  · apply takeCell
    · decide +kernel
    · exact part_skmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_skn : scan (.fork initial deck) 15 f_skn 3 1418 1913 = true := by decide +kernel
theorem part_sko : scan (.fork initial deck) 15 f_sko 3 1518 1914 = true := by decide +kernel
theorem part_skp : scan (.fork initial deck) 15 f_skp 3 1618 1915 = true := by decide +kernel
theorem part_skq : scan (.fork initial deck) 15 f_skq 3 1718 1916 = true := by decide +kernel
theorem part_skra : scan (.fork initial deck) 14 f_skra 4 1818 19170 = true := by decide +kernel
theorem part_skrb : scan (.fork initial deck) 14 f_skrb 4 2818 19171 = true := by decide +kernel
theorem part_skrc : scan (.fork initial deck) 14 f_skrc 4 3818 19172 = true := by decide +kernel
theorem part_skrd : scan (.fork initial deck) 14 f_skrd 4 4818 19173 = true := by decide +kernel
theorem part_skrm : scan (.fork initial deck) 14 f_skrm 4 13818 19182 = true := by decide +kernel
theorem part_skrn : scan (.fork initial deck) 14 f_skrn 4 14818 19183 = true := by decide +kernel
theorem part_skr : scan (.fork initial deck) 15 f_skr 3 1818 1917 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_skra
  · apply takeCell
    · decide +kernel
    · exact part_skrb
  · apply takeCell
    · decide +kernel
    · exact part_skrc
  · apply takeCell
    · decide +kernel
    · exact part_skrd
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
    · exact part_skrm
  · apply takeCell
    · decide +kernel
    · exact part_skrn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_skse : scan (.fork initial deck) 14 f_skse 4 5918 19184 = true := by decide +kernel
theorem part_sksf : scan (.fork initial deck) 14 f_sksf 4 6918 19185 = true := by decide +kernel
theorem part_sksj : scan (.fork initial deck) 14 f_sksj 4 10918 19189 = true := by decide +kernel
theorem part_sksk : scan (.fork initial deck) 14 f_sksk 4 11918 19190 = true := by decide +kernel
theorem part_sksl : scan (.fork initial deck) 14 f_sksl 4 12918 19191 = true := by decide +kernel
theorem part_sksm : scan (.fork initial deck) 14 f_sksm 4 13918 19192 = true := by decide +kernel
theorem part_skso : scan (.fork initial deck) 14 f_skso 4 15918 19194 = true := by decide +kernel
theorem part_sksq : scan (.fork initial deck) 14 f_sksq 4 17918 19196 = true := by decide +kernel
theorem part_sksr : scan (.fork initial deck) 14 f_sksr 4 18918 19197 = true := by decide +kernel
theorem part_skss : scan (.fork initial deck) 14 f_skss 4 19918 19198 = true := by decide +kernel
theorem part_sks : scan (.fork initial deck) 15 f_sks 3 1918 1918 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skse
  · apply takeCell
    · decide +kernel
    · exact part_sksf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sksj
  · apply takeCell
    · decide +kernel
    · exact part_sksk
  · apply takeCell
    · decide +kernel
    · exact part_sksl
  · apply takeCell
    · decide +kernel
    · exact part_sksm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sksq
  · apply takeCell
    · decide +kernel
    · exact part_sksr
  · apply takeCell
    · decide +kernel
    · exact part_skss

theorem part_sk : scan (.fork initial deck) 16 f_sk 2 118 190 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ska
  · apply takeCell
    · decide +kernel
    · exact part_skb
  · apply takeCell
    · decide +kernel
    · exact part_skc
  · apply takeCell
    · decide +kernel
    · exact part_skd
  · apply takeCell
    · decide +kernel
    · exact part_ske
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ski
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_skk
  · apply takeCell
    · decide +kernel
    · exact part_skl
  · apply takeCell
    · decide +kernel
    · exact part_skm
  · apply takeCell
    · decide +kernel
    · exact part_skn
  · apply takeCell
    · decide +kernel
    · exact part_sko
  · apply takeCell
    · decide +kernel
    · exact part_skp
  · apply takeCell
    · decide +kernel
    · exact part_skq
  · apply takeCell
    · decide +kernel
    · exact part_skr
  · apply takeCell
    · decide +kernel
    · exact part_sks

theorem part_slb : scan (.fork initial deck) 15 f_slb 3 228 1911 = true := by decide +kernel
theorem part_sld : scan (.fork initial deck) 15 f_sld 3 428 1913 = true := by decide +kernel
theorem part_sle : scan (.fork initial deck) 15 f_sle 3 528 1914 = true := by decide +kernel
theorem part_slf : scan (.fork initial deck) 15 f_slf 3 628 1915 = true := by decide +kernel
theorem part_slh : scan (.fork initial deck) 15 f_slh 3 828 1917 = true := by decide +kernel
theorem part_sli : scan (.fork initial deck) 15 f_sli 3 928 1918 = true := by decide +kernel
theorem part_slj : scan (.fork initial deck) 15 f_slj 3 1028 1919 = true := by decide +kernel
theorem part_slk : scan (.fork initial deck) 15 f_slk 3 1128 1920 = true := by decide +kernel
theorem part_sllc : scan (.fork initial deck) 14 f_sllc 4 3228 19212 = true := by decide +kernel
theorem part_slle : scan (.fork initial deck) 14 f_slle 4 5228 19214 = true := by decide +kernel
theorem part_sllf : scan (.fork initial deck) 14 f_sllf 4 6228 19215 = true := by decide +kernel
theorem part_sllg : scan (.fork initial deck) 14 f_sllg 4 7228 19216 = true := by decide +kernel
theorem part_sll : scan (.fork initial deck) 15 f_sll 3 1228 1921 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sllc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_slle
  · apply takeCell
    · decide +kernel
    · exact part_sllf
  · apply takeCell
    · decide +kernel
    · exact part_sllg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_slmb : scan (.fork initial deck) 14 f_slmb 4 2328 19221 = true := by decide +kernel
theorem part_slmc : scan (.fork initial deck) 14 f_slmc 4 3328 19222 = true := by decide +kernel
theorem part_slmd : scan (.fork initial deck) 14 f_slmd 4 4328 19223 = true := by decide +kernel
theorem part_slmg : scan (.fork initial deck) 14 f_slmg 4 7328 19226 = true := by decide +kernel
theorem part_slmp : scan (.fork initial deck) 14 f_slmp 4 16328 19235 = true := by decide +kernel
theorem part_slmq : scan (.fork initial deck) 14 f_slmq 4 17328 19236 = true := by decide +kernel
theorem part_slm : scan (.fork initial deck) 15 f_slm 3 1328 1922 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_slmb
  · apply takeCell
    · decide +kernel
    · exact part_slmc
  · apply takeCell
    · decide +kernel
    · exact part_slmd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_slmg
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
    · exact part_slmp
  · apply takeCell
    · decide +kernel
    · exact part_slmq
  · decide +kernel
  · decide +kernel

theorem part_sln : scan (.fork initial deck) 15 f_sln 3 1428 1923 = true := by decide +kernel
theorem part_slo : scan (.fork initial deck) 15 f_slo 3 1528 1924 = true := by decide +kernel
theorem part_slp : scan (.fork initial deck) 15 f_slp 3 1628 1925 = true := by decide +kernel
theorem part_slr : scan (.fork initial deck) 15 f_slr 3 1828 1927 = true := by decide +kernel
theorem part_sl : scan (.fork initial deck) 16 f_sl 2 128 191 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_slb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sld
  · apply takeCell
    · decide +kernel
    · exact part_sle
  · apply takeCell
    · decide +kernel
    · exact part_slf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_slh
  · apply takeCell
    · decide +kernel
    · exact part_sli
  · apply takeCell
    · decide +kernel
    · exact part_slj
  · apply takeCell
    · decide +kernel
    · exact part_slk
  · apply takeCell
    · decide +kernel
    · exact part_sll
  · apply takeCell
    · decide +kernel
    · exact part_slm
  · apply takeCell
    · decide +kernel
    · exact part_sln
  · apply takeCell
    · decide +kernel
    · exact part_slo
  · apply takeCell
    · decide +kernel
    · exact part_slp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_slr
  · decide +kernel

theorem part_smc : scan (.fork initial deck) 15 f_smc 3 338 1922 = true := by decide +kernel
theorem part_smem : scan (.fork initial deck) 14 f_smem 4 12538 19252 = true := by decide +kernel
theorem part_smeo : scan (.fork initial deck) 14 f_smeo 4 14538 19254 = true := by decide +kernel
theorem part_smeq : scan (.fork initial deck) 14 f_smeq 4 16538 19256 = true := by decide +kernel
theorem part_smes : scan (.fork initial deck) 14 f_smes 4 18538 19258 = true := by decide +kernel
theorem part_sme : scan (.fork initial deck) 15 f_sme 3 538 1924 = true := by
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
    · exact part_smem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smeq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smes

theorem part_smfj : scan (.fork initial deck) 14 f_smfj 4 9638 19259 = true := by decide +kernel
theorem part_smfk : scan (.fork initial deck) 14 f_smfk 4 10638 19260 = true := by decide +kernel
theorem part_smfm : scan (.fork initial deck) 14 f_smfm 4 12638 19262 = true := by decide +kernel
theorem part_smfp : scan (.fork initial deck) 14 f_smfp 4 15638 19265 = true := by decide +kernel
theorem part_smf : scan (.fork initial deck) 15 f_smf 3 638 1925 = true := by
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
    · exact part_smfj
  · apply takeCell
    · decide +kernel
    · exact part_smfk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smfm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smfp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_smgg : scan (.fork initial deck) 14 f_smgg 4 6738 19266 = true := by decide +kernel
theorem part_smgh : scan (.fork initial deck) 14 f_smgh 4 7738 19267 = true := by decide +kernel
theorem part_smgi : scan (.fork initial deck) 14 f_smgi 4 8738 19268 = true := by decide +kernel
theorem part_smgj : scan (.fork initial deck) 14 f_smgj 4 9738 19269 = true := by decide +kernel
theorem part_smgn : scan (.fork initial deck) 14 f_smgn 4 13738 19273 = true := by decide +kernel
theorem part_smg : scan (.fork initial deck) 15 f_smg 3 738 1926 = true := by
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
    · exact part_smgg
  · apply takeCell
    · decide +kernel
    · exact part_smgh
  · apply takeCell
    · decide +kernel
    · exact part_smgi
  · apply takeCell
    · decide +kernel
    · exact part_smgj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_smh : scan (.fork initial deck) 15 f_smh 3 838 1927 = true := by decide +kernel
theorem part_smia : scan (.fork initial deck) 14 f_smia 4 938 19280 = true := by decide +kernel
theorem part_smib : scan (.fork initial deck) 14 f_smib 4 1938 19281 = true := by decide +kernel
theorem part_smic : scan (.fork initial deck) 14 f_smic 4 2938 19282 = true := by decide +kernel
theorem part_smid : scan (.fork initial deck) 14 f_smid 4 3938 19283 = true := by decide +kernel
theorem part_smir : scan (.fork initial deck) 14 f_smir 4 17938 19297 = true := by decide +kernel
theorem part_smi : scan (.fork initial deck) 15 f_smi 3 938 1928 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_smia
  · apply takeCell
    · decide +kernel
    · exact part_smib
  · apply takeCell
    · decide +kernel
    · exact part_smic
  · apply takeCell
    · decide +kernel
    · exact part_smid
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_smir
  · decide +kernel

theorem part_smj : scan (.fork initial deck) 15 f_smj 3 1038 1929 = true := by decide +kernel
theorem part_smk : scan (.fork initial deck) 15 f_smk 3 1138 1930 = true := by decide +kernel
theorem part_sml : scan (.fork initial deck) 15 f_sml 3 1238 1931 = true := by decide +kernel
theorem part_smm : scan (.fork initial deck) 15 f_smm 3 1338 1932 = true := by decide +kernel
theorem part_smn : scan (.fork initial deck) 15 f_smn 3 1438 1933 = true := by decide +kernel
theorem part_smo : scan (.fork initial deck) 15 f_smo 3 1538 1934 = true := by decide +kernel
theorem part_smsi : scan (.fork initial deck) 14 f_smsi 4 9938 19388 = true := by decide +kernel
theorem part_smsj : scan (.fork initial deck) 14 f_smsj 4 10938 19389 = true := by decide +kernel
theorem part_smsk : scan (.fork initial deck) 14 f_smsk 4 11938 19390 = true := by decide +kernel
theorem part_smso : scan (.fork initial deck) 14 f_smso 4 15938 19394 = true := by decide +kernel
theorem part_smsq : scan (.fork initial deck) 14 f_smsq 4 17938 19396 = true := by decide +kernel
theorem part_sms : scan (.fork initial deck) 15 f_sms 3 1938 1938 = true := by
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
    · exact part_smsi
  · apply takeCell
    · decide +kernel
    · exact part_smsj
  · apply takeCell
    · decide +kernel
    · exact part_smsk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smsq
  · decide +kernel
  · decide +kernel

theorem part_sm : scan (.fork initial deck) 16 f_sm 2 138 192 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_smc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sme
  · apply takeCell
    · decide +kernel
    · exact part_smf
  · apply takeCell
    · decide +kernel
    · exact part_smg
  · apply takeCell
    · decide +kernel
    · exact part_smh
  · apply takeCell
    · decide +kernel
    · exact part_smi
  · apply takeCell
    · decide +kernel
    · exact part_smj
  · apply takeCell
    · decide +kernel
    · exact part_smk
  · apply takeCell
    · decide +kernel
    · exact part_sml
  · apply takeCell
    · decide +kernel
    · exact part_smm
  · apply takeCell
    · decide +kernel
    · exact part_smn
  · apply takeCell
    · decide +kernel
    · exact part_smo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sms

theorem part_snb : scan (.fork initial deck) 15 f_snb 3 248 1931 = true := by decide +kernel
theorem part_snc : scan (.fork initial deck) 15 f_snc 3 348 1932 = true := by decide +kernel
theorem part_snd : scan (.fork initial deck) 15 f_snd 3 448 1933 = true := by decide +kernel
theorem part_sneb : scan (.fork initial deck) 14 f_sneb 4 1548 19341 = true := by decide +kernel
theorem part_snec : scan (.fork initial deck) 14 f_snec 4 2548 19342 = true := by decide +kernel
theorem part_sned : scan (.fork initial deck) 14 f_sned 4 3548 19343 = true := by decide +kernel
theorem part_snej : scan (.fork initial deck) 14 f_snej 4 9548 19349 = true := by decide +kernel
theorem part_snel : scan (.fork initial deck) 14 f_snel 4 11548 19351 = true := by decide +kernel
theorem part_sneq : scan (.fork initial deck) 14 f_sneq 4 16548 19356 = true := by decide +kernel
theorem part_sner : scan (.fork initial deck) 14 f_sner 4 17548 19357 = true := by decide +kernel
theorem part_snes : scan (.fork initial deck) 14 f_snes 4 18548 19358 = true := by decide +kernel
theorem part_sne : scan (.fork initial deck) 15 f_sne 3 548 1934 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sneb
  · apply takeCell
    · decide +kernel
    · exact part_snec
  · apply takeCell
    · decide +kernel
    · exact part_sned
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_snej
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_snel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sneq
  · apply takeCell
    · decide +kernel
    · exact part_sner
  · apply takeCell
    · decide +kernel
    · exact part_snes

theorem part_snfa : scan (.fork initial deck) 14 f_snfa 4 648 19350 = true := by decide +kernel
theorem part_snfn : scan (.fork initial deck) 14 f_snfn 4 13648 19363 = true := by decide +kernel
theorem part_snfo : scan (.fork initial deck) 14 f_snfo 4 14648 19364 = true := by decide +kernel
theorem part_snfp : scan (.fork initial deck) 14 f_snfp 4 15648 19365 = true := by decide +kernel
theorem part_snfq : scan (.fork initial deck) 14 f_snfq 4 16648 19366 = true := by decide +kernel
theorem part_snf : scan (.fork initial deck) 15 f_snf 3 648 1935 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_snfa
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_snfn
  · apply takeCell
    · decide +kernel
    · exact part_snfo
  · apply takeCell
    · decide +kernel
    · exact part_snfp
  · apply takeCell
    · decide +kernel
    · exact part_snfq
  · decide +kernel
  · decide +kernel

theorem part_snh : scan (.fork initial deck) 15 f_snh 3 848 1937 = true := by decide +kernel
theorem part_sni : scan (.fork initial deck) 15 f_sni 3 948 1938 = true := by decide +kernel
theorem part_snj : scan (.fork initial deck) 15 f_snj 3 1048 1939 = true := by decide +kernel
theorem part_snk : scan (.fork initial deck) 15 f_snk 3 1148 1940 = true := by decide +kernel
theorem part_snp : scan (.fork initial deck) 15 f_snp 3 1648 1945 = true := by decide +kernel
theorem part_snq : scan (.fork initial deck) 15 f_snq 3 1748 1946 = true := by decide +kernel
theorem part_sn : scan (.fork initial deck) 16 f_sn 2 148 193 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_snb
  · apply takeCell
    · decide +kernel
    · exact part_snc
  · apply takeCell
    · decide +kernel
    · exact part_snd
  · apply takeCell
    · decide +kernel
    · exact part_sne
  · apply takeCell
    · decide +kernel
    · exact part_snf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_snh
  · apply takeCell
    · decide +kernel
    · exact part_sni
  · apply takeCell
    · decide +kernel
    · exact part_snj
  · apply takeCell
    · decide +kernel
    · exact part_snk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_snp
  · apply takeCell
    · decide +kernel
    · exact part_snq
  · decide +kernel
  · decide +kernel

theorem part_soaa : scan (.fork initial deck) 14 f_soaa 4 158 19400 = true := by decide +kernel
theorem part_soab : scan (.fork initial deck) 14 f_soab 4 1158 19401 = true := by decide +kernel
theorem part_soac : scan (.fork initial deck) 14 f_soac 4 2158 19402 = true := by decide +kernel
theorem part_soae : scan (.fork initial deck) 14 f_soae 4 4158 19404 = true := by decide +kernel
theorem part_soaq : scan (.fork initial deck) 14 f_soaq 4 16158 19416 = true := by decide +kernel
theorem part_soar : scan (.fork initial deck) 14 f_soar 4 17158 19417 = true := by decide +kernel
theorem part_soas : scan (.fork initial deck) 14 f_soas 4 18158 19418 = true := by decide +kernel
theorem part_soa : scan (.fork initial deck) 15 f_soa 3 158 1940 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_soaa
  · apply takeCell
    · decide +kernel
    · exact part_soab
  · apply takeCell
    · decide +kernel
    · exact part_soac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_soae
  · decide +kernel
  · decide +kernel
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
    · exact part_soaq
  · apply takeCell
    · decide +kernel
    · exact part_soar
  · apply takeCell
    · decide +kernel
    · exact part_soas

theorem part_sobb : scan (.fork initial deck) 14 f_sobb 4 1258 19411 = true := by decide +kernel
theorem part_sobc : scan (.fork initial deck) 14 f_sobc 4 2258 19412 = true := by decide +kernel
theorem part_sobe : scan (.fork initial deck) 14 f_sobe 4 4258 19414 = true := by decide +kernel
theorem part_sobf : scan (.fork initial deck) 14 f_sobf 4 5258 19415 = true := by decide +kernel
theorem part_sobj : scan (.fork initial deck) 14 f_sobj 4 9258 19419 = true := by decide +kernel
theorem part_sobo : scan (.fork initial deck) 14 f_sobo 4 14258 19424 = true := by decide +kernel
theorem part_sobp : scan (.fork initial deck) 14 f_sobp 4 15258 19425 = true := by decide +kernel
theorem part_sobq : scan (.fork initial deck) 14 f_sobq 4 16258 19426 = true := by decide +kernel
theorem part_sob : scan (.fork initial deck) 15 f_sob 3 258 1941 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sobb
  · apply takeCell
    · decide +kernel
    · exact part_sobc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sobe
  · apply takeCell
    · decide +kernel
    · exact part_sobf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sobj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sobo
  · apply takeCell
    · decide +kernel
    · exact part_sobp
  · apply takeCell
    · decide +kernel
    · exact part_sobq
  · decide +kernel
  · decide +kernel

theorem part_soc : scan (.fork initial deck) 15 f_soc 3 358 1942 = true := by decide +kernel
theorem part_sod : scan (.fork initial deck) 15 f_sod 3 458 1943 = true := by decide +kernel
theorem part_soe : scan (.fork initial deck) 15 f_soe 3 558 1944 = true := by decide +kernel
theorem part_sof : scan (.fork initial deck) 15 f_sof 3 658 1945 = true := by decide +kernel
theorem part_sog : scan (.fork initial deck) 15 f_sog 3 758 1946 = true := by decide +kernel
theorem part_sok : scan (.fork initial deck) 15 f_sok 3 1158 1950 = true := by decide +kernel
theorem part_sol : scan (.fork initial deck) 15 f_sol 3 1258 1951 = true := by decide +kernel
theorem part_som : scan (.fork initial deck) 15 f_som 3 1358 1952 = true := by decide +kernel
theorem part_soo : scan (.fork initial deck) 15 f_soo 3 1558 1954 = true := by decide +kernel
theorem part_sop : scan (.fork initial deck) 15 f_sop 3 1658 1955 = true := by decide +kernel
theorem part_soqa : scan (.fork initial deck) 14 f_soqa 4 1758 19560 = true := by decide +kernel
theorem part_soqc : scan (.fork initial deck) 14 f_soqc 4 3758 19562 = true := by decide +kernel
theorem part_soqe : scan (.fork initial deck) 14 f_soqe 4 5758 19564 = true := by decide +kernel
theorem part_soqo : scan (.fork initial deck) 14 f_soqo 4 15758 19574 = true := by decide +kernel
theorem part_soqq : scan (.fork initial deck) 14 f_soqq 4 17758 19576 = true := by decide +kernel
theorem part_soqs : scan (.fork initial deck) 14 f_soqs 4 19758 19578 = true := by decide +kernel
theorem part_soq : scan (.fork initial deck) 15 f_soq 3 1758 1956 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_soqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_soqc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_soqe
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
    · exact part_soqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_soqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_soqs

theorem part_sor : scan (.fork initial deck) 15 f_sor 3 1858 1957 = true := by decide +kernel
theorem part_sos : scan (.fork initial deck) 15 f_sos 3 1958 1958 = true := by decide +kernel
theorem part_so : scan (.fork initial deck) 16 f_so 2 158 194 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_soa
  · apply takeCell
    · decide +kernel
    · exact part_sob
  · apply takeCell
    · decide +kernel
    · exact part_soc
  · apply takeCell
    · decide +kernel
    · exact part_sod
  · apply takeCell
    · decide +kernel
    · exact part_soe
  · apply takeCell
    · decide +kernel
    · exact part_sof
  · apply takeCell
    · decide +kernel
    · exact part_sog
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sok
  · apply takeCell
    · decide +kernel
    · exact part_sol
  · apply takeCell
    · decide +kernel
    · exact part_som
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_soo
  · apply takeCell
    · decide +kernel
    · exact part_sop
  · apply takeCell
    · decide +kernel
    · exact part_soq
  · apply takeCell
    · decide +kernel
    · exact part_sor
  · apply takeCell
    · decide +kernel
    · exact part_sos

theorem part_spa : scan (.fork initial deck) 15 f_spa 3 168 1950 = true := by decide +kernel
theorem part_spb : scan (.fork initial deck) 15 f_spb 3 268 1951 = true := by decide +kernel
theorem part_spc : scan (.fork initial deck) 15 f_spc 3 368 1952 = true := by decide +kernel
theorem part_spd : scan (.fork initial deck) 15 f_spd 3 468 1953 = true := by decide +kernel
theorem part_spj : scan (.fork initial deck) 15 f_spj 3 1068 1959 = true := by decide +kernel
theorem part_spk : scan (.fork initial deck) 15 f_spk 3 1168 1960 = true := by decide +kernel
theorem part_spl : scan (.fork initial deck) 15 f_spl 3 1268 1961 = true := by decide +kernel
theorem part_spm : scan (.fork initial deck) 15 f_spm 3 1368 1962 = true := by decide +kernel
theorem part_spn : scan (.fork initial deck) 15 f_spn 3 1468 1963 = true := by decide +kernel
theorem part_sp : scan (.fork initial deck) 16 f_sp 2 168 195 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_spa
  · apply takeCell
    · decide +kernel
    · exact part_spb
  · apply takeCell
    · decide +kernel
    · exact part_spc
  · apply takeCell
    · decide +kernel
    · exact part_spd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_spj
  · apply takeCell
    · decide +kernel
    · exact part_spk
  · apply takeCell
    · decide +kernel
    · exact part_spl
  · apply takeCell
    · decide +kernel
    · exact part_spm
  · apply takeCell
    · decide +kernel
    · exact part_spn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_sqf : scan (.fork initial deck) 15 f_sqf 3 678 1965 = true := by decide +kernel
theorem part_sqi : scan (.fork initial deck) 15 f_sqi 3 978 1968 = true := by decide +kernel
theorem part_sqk : scan (.fork initial deck) 15 f_sqk 3 1178 1970 = true := by decide +kernel
theorem part_sql : scan (.fork initial deck) 15 f_sql 3 1278 1971 = true := by decide +kernel
theorem part_sqm : scan (.fork initial deck) 15 f_sqm 3 1378 1972 = true := by decide +kernel
theorem part_sqn : scan (.fork initial deck) 15 f_sqn 3 1478 1973 = true := by decide +kernel
theorem part_sqo : scan (.fork initial deck) 15 f_sqo 3 1578 1974 = true := by decide +kernel
theorem part_sqp : scan (.fork initial deck) 15 f_sqp 3 1678 1975 = true := by decide +kernel
theorem part_sqq : scan (.fork initial deck) 15 f_sqq 3 1778 1976 = true := by decide +kernel
theorem part_sqs : scan (.fork initial deck) 15 f_sqs 3 1978 1978 = true := by decide +kernel
theorem part_sq : scan (.fork initial deck) 16 f_sq 2 178 196 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sqf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sqk
  · apply takeCell
    · decide +kernel
    · exact part_sql
  · apply takeCell
    · decide +kernel
    · exact part_sqm
  · apply takeCell
    · decide +kernel
    · exact part_sqn
  · apply takeCell
    · decide +kernel
    · exact part_sqo
  · apply takeCell
    · decide +kernel
    · exact part_sqp
  · apply takeCell
    · decide +kernel
    · exact part_sqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sqs

theorem part_srg : scan (.fork initial deck) 15 f_srg 3 788 1976 = true := by decide +kernel
theorem part_sri : scan (.fork initial deck) 15 f_sri 3 988 1978 = true := by decide +kernel
theorem part_srj : scan (.fork initial deck) 15 f_srj 3 1088 1979 = true := by decide +kernel
theorem part_srm : scan (.fork initial deck) 15 f_srm 3 1388 1982 = true := by decide +kernel
theorem part_srn : scan (.fork initial deck) 15 f_srn 3 1488 1983 = true := by decide +kernel
theorem part_sro : scan (.fork initial deck) 15 f_sro 3 1588 1984 = true := by decide +kernel
theorem part_srp : scan (.fork initial deck) 15 f_srp 3 1688 1985 = true := by decide +kernel
theorem part_srro : scan (.fork initial deck) 14 f_srro 4 15888 19884 = true := by decide +kernel
theorem part_srrp : scan (.fork initial deck) 14 f_srrp 4 16888 19885 = true := by decide +kernel
theorem part_srrq : scan (.fork initial deck) 14 f_srrq 4 17888 19886 = true := by decide +kernel
theorem part_srr : scan (.fork initial deck) 15 f_srr 3 1888 1987 = true := by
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
    · exact part_srro
  · apply takeCell
    · decide +kernel
    · exact part_srrp
  · apply takeCell
    · decide +kernel
    · exact part_srrq
  · decide +kernel
  · decide +kernel

theorem part_sr : scan (.fork initial deck) 16 f_sr 2 188 197 = true := by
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
    · exact part_srg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sri
  · apply takeCell
    · decide +kernel
    · exact part_srj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_srm
  · apply takeCell
    · decide +kernel
    · exact part_srn
  · apply takeCell
    · decide +kernel
    · exact part_sro
  · apply takeCell
    · decide +kernel
    · exact part_srp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_srr
  · decide +kernel

theorem part_ssa : scan (.fork initial deck) 15 f_ssa 3 198 1980 = true := by decide +kernel
theorem part_ssb : scan (.fork initial deck) 15 f_ssb 3 298 1981 = true := by decide +kernel
theorem part_ssca : scan (.fork initial deck) 14 f_ssca 4 398 19820 = true := by decide +kernel
theorem part_sscb : scan (.fork initial deck) 14 f_sscb 4 1398 19821 = true := by decide +kernel
theorem part_sscc : scan (.fork initial deck) 14 f_sscc 4 2398 19822 = true := by decide +kernel
theorem part_ssce : scan (.fork initial deck) 14 f_ssce 4 4398 19824 = true := by decide +kernel
theorem part_sscf : scan (.fork initial deck) 14 f_sscf 4 5398 19825 = true := by decide +kernel
theorem part_sscg : scan (.fork initial deck) 14 f_sscg 4 6398 19826 = true := by decide +kernel
theorem part_ssch : scan (.fork initial deck) 14 f_ssch 4 7398 19827 = true := by decide +kernel
theorem part_ssci : scan (.fork initial deck) 14 f_ssci 4 8398 19828 = true := by decide +kernel
theorem part_sscq : scan (.fork initial deck) 14 f_sscq 4 16398 19836 = true := by decide +kernel
theorem part_ssc : scan (.fork initial deck) 15 f_ssc 3 398 1982 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ssca
  · apply takeCell
    · decide +kernel
    · exact part_sscb
  · apply takeCell
    · decide +kernel
    · exact part_sscc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssce
  · apply takeCell
    · decide +kernel
    · exact part_sscf
  · apply takeCell
    · decide +kernel
    · exact part_sscg
  · apply takeCell
    · decide +kernel
    · exact part_ssch
  · apply takeCell
    · decide +kernel
    · exact part_ssci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sscq
  · decide +kernel
  · decide +kernel

theorem part_ssd : scan (.fork initial deck) 15 f_ssd 3 498 1983 = true := by decide +kernel
theorem part_sse : scan (.fork initial deck) 15 f_sse 3 598 1984 = true := by decide +kernel
theorem part_ssga : scan (.fork initial deck) 14 f_ssga 4 798 19860 = true := by decide +kernel
theorem part_ssge : scan (.fork initial deck) 14 f_ssge 4 4798 19864 = true := by decide +kernel
theorem part_ssgh : scan (.fork initial deck) 14 f_ssgh 4 7798 19867 = true := by decide +kernel
theorem part_ssgi : scan (.fork initial deck) 14 f_ssgi 4 8798 19868 = true := by decide +kernel
theorem part_ssgj : scan (.fork initial deck) 14 f_ssgj 4 9798 19869 = true := by decide +kernel
theorem part_ssgl : scan (.fork initial deck) 14 f_ssgl 4 11798 19871 = true := by decide +kernel
theorem part_ssgm : scan (.fork initial deck) 14 f_ssgm 4 12798 19872 = true := by decide +kernel
theorem part_ssgn : scan (.fork initial deck) 14 f_ssgn 4 13798 19873 = true := by decide +kernel
theorem part_ssgo : scan (.fork initial deck) 14 f_ssgo 4 14798 19874 = true := by decide +kernel
theorem part_ssgq : scan (.fork initial deck) 14 f_ssgq 4 16798 19876 = true := by decide +kernel
theorem part_ssgs : scan (.fork initial deck) 14 f_ssgs 4 18798 19878 = true := by decide +kernel
theorem part_ssg : scan (.fork initial deck) 15 f_ssg 3 798 1986 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ssga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssge
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssgh
  · apply takeCell
    · decide +kernel
    · exact part_ssgi
  · apply takeCell
    · decide +kernel
    · exact part_ssgj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssgl
  · apply takeCell
    · decide +kernel
    · exact part_ssgm
  · apply takeCell
    · decide +kernel
    · exact part_ssgn
  · apply takeCell
    · decide +kernel
    · exact part_ssgo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssgq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssgs

theorem part_ssh : scan (.fork initial deck) 15 f_ssh 3 898 1987 = true := by decide +kernel
theorem part_ssi : scan (.fork initial deck) 15 f_ssi 3 998 1988 = true := by decide +kernel
theorem part_ssj : scan (.fork initial deck) 15 f_ssj 3 1098 1989 = true := by decide +kernel
theorem part_sskc : scan (.fork initial deck) 14 f_sskc 4 3198 19902 = true := by decide +kernel
theorem part_sskd : scan (.fork initial deck) 14 f_sskd 4 4198 19903 = true := by decide +kernel
theorem part_sske : scan (.fork initial deck) 14 f_sske 4 5198 19904 = true := by decide +kernel
theorem part_sski : scan (.fork initial deck) 14 f_sski 4 9198 19908 = true := by decide +kernel
theorem part_sskj : scan (.fork initial deck) 14 f_sskj 4 10198 19909 = true := by decide +kernel
theorem part_sskk : scan (.fork initial deck) 14 f_sskk 4 11198 19910 = true := by decide +kernel
theorem part_sskm : scan (.fork initial deck) 14 f_sskm 4 13198 19912 = true := by decide +kernel
theorem part_sskn : scan (.fork initial deck) 14 f_sskn 4 14198 19913 = true := by decide +kernel
theorem part_ssko : scan (.fork initial deck) 14 f_ssko 4 15198 19914 = true := by decide +kernel
theorem part_sskq : scan (.fork initial deck) 14 f_sskq 4 17198 19916 = true := by decide +kernel
theorem part_sskr : scan (.fork initial deck) 14 f_sskr 4 18198 19917 = true := by decide +kernel
theorem part_ssks : scan (.fork initial deck) 14 f_ssks 4 19198 19918 = true := by decide +kernel
theorem part_ssk : scan (.fork initial deck) 15 f_ssk 3 1198 1990 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sskc
  · apply takeCell
    · decide +kernel
    · exact part_sskd
  · apply takeCell
    · decide +kernel
    · exact part_sske
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sski
  · apply takeCell
    · decide +kernel
    · exact part_sskj
  · apply takeCell
    · decide +kernel
    · exact part_sskk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sskm
  · apply takeCell
    · decide +kernel
    · exact part_sskn
  · apply takeCell
    · decide +kernel
    · exact part_ssko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_sskq
  · apply takeCell
    · decide +kernel
    · exact part_sskr
  · apply takeCell
    · decide +kernel
    · exact part_ssks

theorem part_ssl : scan (.fork initial deck) 15 f_ssl 3 1298 1991 = true := by decide +kernel
theorem part_ssme : scan (.fork initial deck) 14 f_ssme 4 5398 19924 = true := by decide +kernel
theorem part_ssmm : scan (.fork initial deck) 14 f_ssmm 4 13398 19932 = true := by decide +kernel
theorem part_ssmn : scan (.fork initial deck) 14 f_ssmn 4 14398 19933 = true := by decide +kernel
theorem part_ssmo : scan (.fork initial deck) 14 f_ssmo 4 15398 19934 = true := by decide +kernel
theorem part_ssms : scan (.fork initial deck) 14 f_ssms 4 19398 19938 = true := by decide +kernel
theorem part_ssm : scan (.fork initial deck) 15 f_ssm 3 1398 1992 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssmm
  · apply takeCell
    · decide +kernel
    · exact part_ssmn
  · apply takeCell
    · decide +kernel
    · exact part_ssmo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssms

theorem part_ssn : scan (.fork initial deck) 15 f_ssn 3 1498 1993 = true := by decide +kernel
theorem part_ssoa : scan (.fork initial deck) 14 f_ssoa 4 1598 19940 = true := by decide +kernel
theorem part_ssoe : scan (.fork initial deck) 14 f_ssoe 4 5598 19944 = true := by decide +kernel
theorem part_ssoo : scan (.fork initial deck) 14 f_ssoo 4 15598 19954 = true := by decide +kernel
theorem part_ssoq : scan (.fork initial deck) 14 f_ssoq 4 17598 19956 = true := by decide +kernel
theorem part_ssos : scan (.fork initial deck) 14 f_ssos 4 19598 19958 = true := by decide +kernel
theorem part_sso : scan (.fork initial deck) 15 f_sso 3 1598 1994 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ssoa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssoe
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
    · exact part_ssoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssos

theorem part_ssp : scan (.fork initial deck) 15 f_ssp 3 1698 1995 = true := by decide +kernel
theorem part_ssq : scan (.fork initial deck) 15 f_ssq 3 1798 1996 = true := by decide +kernel
theorem part_ssr : scan (.fork initial deck) 15 f_ssr 3 1898 1997 = true := by decide +kernel
theorem part_sss : scan (.fork initial deck) 15 f_sss 3 1998 1998 = true := by decide +kernel
theorem part_ss : scan (.fork initial deck) 16 f_ss 2 198 198 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ssa
  · apply takeCell
    · decide +kernel
    · exact part_ssb
  · apply takeCell
    · decide +kernel
    · exact part_ssc
  · apply takeCell
    · decide +kernel
    · exact part_ssd
  · apply takeCell
    · decide +kernel
    · exact part_sse
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ssg
  · apply takeCell
    · decide +kernel
    · exact part_ssh
  · apply takeCell
    · decide +kernel
    · exact part_ssi
  · apply takeCell
    · decide +kernel
    · exact part_ssj
  · apply takeCell
    · decide +kernel
    · exact part_ssk
  · apply takeCell
    · decide +kernel
    · exact part_ssl
  · apply takeCell
    · decide +kernel
    · exact part_ssm
  · apply takeCell
    · decide +kernel
    · exact part_ssn
  · apply takeCell
    · decide +kernel
    · exact part_sso
  · apply takeCell
    · decide +kernel
    · exact part_ssp
  · apply takeCell
    · decide +kernel
    · exact part_ssq
  · apply takeCell
    · decide +kernel
    · exact part_ssr
  · apply takeCell
    · decide +kernel
    · exact part_sss

theorem part_s : scan (.fork initial deck) 17 f_s 1 18 18 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_sa
  · apply takeCell
    · decide +kernel
    · exact part_sb
  · apply takeCell
    · decide +kernel
    · exact part_sc
  · apply takeCell
    · decide +kernel
    · exact part_sd
  · apply takeCell
    · decide +kernel
    · exact part_se
  · apply takeCell
    · decide +kernel
    · exact part_sf
  · apply takeCell
    · decide +kernel
    · exact part_sg
  · apply takeCell
    · decide +kernel
    · exact part_sh
  · apply takeCell
    · decide +kernel
    · exact part_si
  · apply takeCell
    · decide +kernel
    · exact part_sj
  · apply takeCell
    · decide +kernel
    · exact part_sk
  · apply takeCell
    · decide +kernel
    · exact part_sl
  · apply takeCell
    · decide +kernel
    · exact part_sm
  · apply takeCell
    · decide +kernel
    · exact part_sn
  · apply takeCell
    · decide +kernel
    · exact part_so
  · apply takeCell
    · decide +kernel
    · exact part_sp
  · apply takeCell
    · decide +kernel
    · exact part_sq
  · apply takeCell
    · decide +kernel
    · exact part_sr
  · apply takeCell
    · decide +kernel
    · exact part_ss

end FourPhase.Prefix.Exacts
