import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_qaaa : scan (.fork initial deck) 14 f_qaaa 4 16 16000 = true := by decide +kernel
theorem part_qaab : scan (.fork initial deck) 14 f_qaab 4 1016 16001 = true := by decide +kernel
theorem part_qaac : scan (.fork initial deck) 14 f_qaac 4 2016 16002 = true := by decide +kernel
theorem part_qaae : scan (.fork initial deck) 14 f_qaae 4 4016 16004 = true := by decide +kernel
theorem part_qaaq : scan (.fork initial deck) 14 f_qaaq 4 16016 16016 = true := by decide +kernel
theorem part_qaas : scan (.fork initial deck) 14 f_qaas 4 18016 16018 = true := by decide +kernel
theorem part_qaa : scan (.fork initial deck) 15 f_qaa 3 16 1600 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qaaa
  · apply takeCell
    · decide +kernel
    · exact part_qaab
  · apply takeCell
    · decide +kernel
    · exact part_qaac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qaae
  · decide +kernel
  · decide +kernel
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
    · exact part_qaaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qaas

theorem part_qab : scan (.fork initial deck) 15 f_qab 3 116 1601 = true := by decide +kernel
theorem part_qac : scan (.fork initial deck) 15 f_qac 3 216 1602 = true := by decide +kernel
theorem part_qae : scan (.fork initial deck) 15 f_qae 3 416 1604 = true := by decide +kernel
theorem part_qaf : scan (.fork initial deck) 15 f_qaf 3 516 1605 = true := by decide +kernel
theorem part_qag : scan (.fork initial deck) 15 f_qag 3 616 1606 = true := by decide +kernel
theorem part_qai : scan (.fork initial deck) 15 f_qai 3 816 1608 = true := by decide +kernel
theorem part_qak : scan (.fork initial deck) 15 f_qak 3 1016 1610 = true := by decide +kernel
theorem part_qam : scan (.fork initial deck) 15 f_qam 3 1216 1612 = true := by decide +kernel
theorem part_qao : scan (.fork initial deck) 15 f_qao 3 1416 1614 = true := by decide +kernel
theorem part_qaqa : scan (.fork initial deck) 14 f_qaqa 4 1616 16160 = true := by decide +kernel
theorem part_qaqb : scan (.fork initial deck) 14 f_qaqb 4 2616 16161 = true := by decide +kernel
theorem part_qaqc : scan (.fork initial deck) 14 f_qaqc 4 3616 16162 = true := by decide +kernel
theorem part_qaqq : scan (.fork initial deck) 14 f_qaqq 4 17616 16176 = true := by decide +kernel
theorem part_qaq : scan (.fork initial deck) 15 f_qaq 3 1616 1616 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qaqa
  · apply takeCell
    · decide +kernel
    · exact part_qaqb
  · apply takeCell
    · decide +kernel
    · exact part_qaqc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_qaqq
  · decide +kernel
  · decide +kernel

theorem part_qar : scan (.fork initial deck) 15 f_qar 3 1716 1617 = true := by decide +kernel
theorem part_qa : scan (.fork initial deck) 16 f_qa 2 16 160 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qaa
  · apply takeCell
    · decide +kernel
    · exact part_qab
  · apply takeCell
    · decide +kernel
    · exact part_qac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qae
  · apply takeCell
    · decide +kernel
    · exact part_qaf
  · apply takeCell
    · decide +kernel
    · exact part_qag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qaq
  · apply takeCell
    · decide +kernel
    · exact part_qar
  · decide +kernel

theorem part_qba : scan (.fork initial deck) 15 f_qba 3 26 1610 = true := by decide +kernel
theorem part_qbb : scan (.fork initial deck) 15 f_qbb 3 126 1611 = true := by decide +kernel
theorem part_qbe : scan (.fork initial deck) 15 f_qbe 3 426 1614 = true := by decide +kernel
theorem part_qbf : scan (.fork initial deck) 15 f_qbf 3 526 1615 = true := by decide +kernel
theorem part_qbmb : scan (.fork initial deck) 14 f_qbmb 4 2226 16221 = true := by decide +kernel
theorem part_qbmc : scan (.fork initial deck) 14 f_qbmc 4 3226 16222 = true := by decide +kernel
theorem part_qbmj : scan (.fork initial deck) 14 f_qbmj 4 10226 16229 = true := by decide +kernel
theorem part_qbmk : scan (.fork initial deck) 14 f_qbmk 4 11226 16230 = true := by decide +kernel
theorem part_qbml : scan (.fork initial deck) 14 f_qbml 4 12226 16231 = true := by decide +kernel
theorem part_qbmr : scan (.fork initial deck) 14 f_qbmr 4 18226 16237 = true := by decide +kernel
theorem part_qbm : scan (.fork initial deck) 15 f_qbm 3 1226 1622 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qbmb
  · apply takeCell
    · decide +kernel
    · exact part_qbmc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qbmj
  · apply takeCell
    · decide +kernel
    · exact part_qbmk
  · apply takeCell
    · decide +kernel
    · exact part_qbml
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qbmr
  · decide +kernel

theorem part_qbn : scan (.fork initial deck) 15 f_qbn 3 1326 1623 = true := by decide +kernel
theorem part_qbo : scan (.fork initial deck) 15 f_qbo 3 1426 1624 = true := by decide +kernel
theorem part_qbq : scan (.fork initial deck) 15 f_qbq 3 1626 1626 = true := by decide +kernel
theorem part_qb : scan (.fork initial deck) 16 f_qb 2 26 161 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qba
  · apply takeCell
    · decide +kernel
    · exact part_qbb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qbe
  · apply takeCell
    · decide +kernel
    · exact part_qbf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qbm
  · apply takeCell
    · decide +kernel
    · exact part_qbn
  · apply takeCell
    · decide +kernel
    · exact part_qbo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qbq
  · decide +kernel
  · decide +kernel

theorem part_qcc : scan (.fork initial deck) 15 f_qcc 3 236 1622 = true := by decide +kernel
theorem part_qcg : scan (.fork initial deck) 15 f_qcg 3 636 1626 = true := by decide +kernel
theorem part_qci : scan (.fork initial deck) 15 f_qci 3 836 1628 = true := by decide +kernel
theorem part_qckc : scan (.fork initial deck) 14 f_qckc 4 3036 16302 = true := by decide +kernel
theorem part_qckg : scan (.fork initial deck) 14 f_qckg 4 7036 16306 = true := by decide +kernel
theorem part_qckk : scan (.fork initial deck) 14 f_qckk 4 11036 16310 = true := by decide +kernel
theorem part_qckl : scan (.fork initial deck) 14 f_qckl 4 12036 16311 = true := by decide +kernel
theorem part_qckm : scan (.fork initial deck) 14 f_qckm 4 13036 16312 = true := by decide +kernel
theorem part_qckq : scan (.fork initial deck) 14 f_qckq 4 17036 16316 = true := by decide +kernel
theorem part_qcks : scan (.fork initial deck) 14 f_qcks 4 19036 16318 = true := by decide +kernel
theorem part_qck : scan (.fork initial deck) 15 f_qck 3 1036 1630 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qckc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qckg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qckk
  · apply takeCell
    · decide +kernel
    · exact part_qckl
  · apply takeCell
    · decide +kernel
    · exact part_qckm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qckq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qcks

theorem part_qcm : scan (.fork initial deck) 15 f_qcm 3 1236 1632 = true := by decide +kernel
theorem part_qco : scan (.fork initial deck) 15 f_qco 3 1436 1634 = true := by decide +kernel
theorem part_qc : scan (.fork initial deck) 16 f_qc 2 36 162 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qcg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qci
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qck
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qcm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qco
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qd : scan (.fork initial deck) 16 f_qd 2 46 163 = true := by decide +kernel
theorem part_qea : scan (.fork initial deck) 15 f_qea 3 56 1640 = true := by decide +kernel
theorem part_qeb : scan (.fork initial deck) 15 f_qeb 3 156 1641 = true := by decide +kernel
theorem part_qec : scan (.fork initial deck) 15 f_qec 3 256 1642 = true := by decide +kernel
theorem part_qee : scan (.fork initial deck) 15 f_qee 3 456 1644 = true := by decide +kernel
theorem part_qef : scan (.fork initial deck) 15 f_qef 3 556 1645 = true := by decide +kernel
theorem part_qeg : scan (.fork initial deck) 15 f_qeg 3 656 1646 = true := by decide +kernel
theorem part_qei : scan (.fork initial deck) 15 f_qei 3 856 1648 = true := by decide +kernel
theorem part_qem : scan (.fork initial deck) 15 f_qem 3 1256 1652 = true := by decide +kernel
theorem part_qeo : scan (.fork initial deck) 15 f_qeo 3 1456 1654 = true := by decide +kernel
theorem part_qeqa : scan (.fork initial deck) 14 f_qeqa 4 1656 16560 = true := by decide +kernel
theorem part_qeqe : scan (.fork initial deck) 14 f_qeqe 4 5656 16564 = true := by decide +kernel
theorem part_qeqi : scan (.fork initial deck) 14 f_qeqi 4 9656 16568 = true := by decide +kernel
theorem part_qeqj : scan (.fork initial deck) 14 f_qeqj 4 10656 16569 = true := by decide +kernel
theorem part_qeqm : scan (.fork initial deck) 14 f_qeqm 4 13656 16572 = true := by decide +kernel
theorem part_qeq : scan (.fork initial deck) 15 f_qeq 3 1656 1656 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qeqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qeqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qeqi
  · apply takeCell
    · decide +kernel
    · exact part_qeqj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qeqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qer : scan (.fork initial deck) 15 f_qer 3 1756 1657 = true := by decide +kernel
theorem part_qe : scan (.fork initial deck) 16 f_qe 2 56 164 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qea
  · apply takeCell
    · decide +kernel
    · exact part_qeb
  · apply takeCell
    · decide +kernel
    · exact part_qec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qee
  · apply takeCell
    · decide +kernel
    · exact part_qef
  · apply takeCell
    · decide +kernel
    · exact part_qeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qeo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qeq
  · apply takeCell
    · decide +kernel
    · exact part_qer
  · decide +kernel

theorem part_qf : scan (.fork initial deck) 16 f_qf 2 66 165 = true := by decide +kernel
theorem part_qg : scan (.fork initial deck) 16 f_qg 2 76 166 = true := by decide +kernel
theorem part_qh : scan (.fork initial deck) 16 f_qh 2 86 167 = true := by decide +kernel
theorem part_qia : scan (.fork initial deck) 15 f_qia 3 96 1680 = true := by decide +kernel
theorem part_qib : scan (.fork initial deck) 15 f_qib 3 196 1681 = true := by decide +kernel
theorem part_qic : scan (.fork initial deck) 15 f_qic 3 296 1682 = true := by decide +kernel
theorem part_qid : scan (.fork initial deck) 15 f_qid 3 396 1683 = true := by decide +kernel
theorem part_qie : scan (.fork initial deck) 15 f_qie 3 496 1684 = true := by decide +kernel
theorem part_qif : scan (.fork initial deck) 15 f_qif 3 596 1685 = true := by decide +kernel
theorem part_qig : scan (.fork initial deck) 15 f_qig 3 696 1686 = true := by decide +kernel
theorem part_qih : scan (.fork initial deck) 15 f_qih 3 796 1687 = true := by decide +kernel
theorem part_qiia : scan (.fork initial deck) 14 f_qiia 4 896 16880 = true := by decide +kernel
theorem part_qiib : scan (.fork initial deck) 14 f_qiib 4 1896 16881 = true := by decide +kernel
theorem part_qiic : scan (.fork initial deck) 14 f_qiic 4 2896 16882 = true := by decide +kernel
theorem part_qiig : scan (.fork initial deck) 14 f_qiig 4 6896 16886 = true := by decide +kernel
theorem part_qiii : scan (.fork initial deck) 14 f_qiii 4 8896 16888 = true := by decide +kernel
theorem part_qiik : scan (.fork initial deck) 14 f_qiik 4 10896 16890 = true := by decide +kernel
theorem part_qiil : scan (.fork initial deck) 14 f_qiil 4 11896 16891 = true := by decide +kernel
theorem part_qiim : scan (.fork initial deck) 14 f_qiim 4 12896 16892 = true := by decide +kernel
theorem part_qiio : scan (.fork initial deck) 14 f_qiio 4 14896 16894 = true := by decide +kernel
theorem part_qiiq : scan (.fork initial deck) 14 f_qiiq 4 16896 16896 = true := by decide +kernel
theorem part_qii : scan (.fork initial deck) 15 f_qii 3 896 1688 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qiia
  · apply takeCell
    · decide +kernel
    · exact part_qiib
  · apply takeCell
    · decide +kernel
    · exact part_qiic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiik
  · apply takeCell
    · decide +kernel
    · exact part_qiil
  · apply takeCell
    · decide +kernel
    · exact part_qiim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiiq
  · decide +kernel
  · decide +kernel

theorem part_qik : scan (.fork initial deck) 15 f_qik 3 1096 1690 = true := by decide +kernel
theorem part_qim : scan (.fork initial deck) 15 f_qim 3 1296 1692 = true := by decide +kernel
theorem part_qiqi : scan (.fork initial deck) 14 f_qiqi 4 9696 16968 = true := by decide +kernel
theorem part_qiqm : scan (.fork initial deck) 14 f_qiqm 4 13696 16972 = true := by decide +kernel
theorem part_qiqq : scan (.fork initial deck) 14 f_qiqq 4 17696 16976 = true := by decide +kernel
theorem part_qiqr : scan (.fork initial deck) 14 f_qiqr 4 18696 16977 = true := by decide +kernel
theorem part_qiq : scan (.fork initial deck) 15 f_qiq 3 1696 1696 = true := by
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
    · exact part_qiqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiqq
  · apply takeCell
    · decide +kernel
    · exact part_qiqr
  · decide +kernel

theorem part_qir : scan (.fork initial deck) 15 f_qir 3 1796 1697 = true := by decide +kernel
theorem part_qis : scan (.fork initial deck) 15 f_qis 3 1896 1698 = true := by decide +kernel
theorem part_qi : scan (.fork initial deck) 16 f_qi 2 96 168 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qia
  · apply takeCell
    · decide +kernel
    · exact part_qib
  · apply takeCell
    · decide +kernel
    · exact part_qic
  · apply takeCell
    · decide +kernel
    · exact part_qid
  · apply takeCell
    · decide +kernel
    · exact part_qie
  · apply takeCell
    · decide +kernel
    · exact part_qif
  · apply takeCell
    · decide +kernel
    · exact part_qig
  · apply takeCell
    · decide +kernel
    · exact part_qih
  · apply takeCell
    · decide +kernel
    · exact part_qii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qiq
  · apply takeCell
    · decide +kernel
    · exact part_qir
  · apply takeCell
    · decide +kernel
    · exact part_qis

theorem part_qja : scan (.fork initial deck) 15 f_qja 3 106 1690 = true := by decide +kernel
theorem part_qje : scan (.fork initial deck) 15 f_qje 3 506 1694 = true := by decide +kernel
theorem part_qjf : scan (.fork initial deck) 15 f_qjf 3 606 1695 = true := by decide +kernel
theorem part_qjj : scan (.fork initial deck) 15 f_qjj 3 1006 1699 = true := by decide +kernel
theorem part_qjn : scan (.fork initial deck) 15 f_qjn 3 1406 1703 = true := by decide +kernel
theorem part_qjo : scan (.fork initial deck) 15 f_qjo 3 1506 1704 = true := by decide +kernel
theorem part_qj : scan (.fork initial deck) 16 f_qj 2 106 169 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qja
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qje
  · apply takeCell
    · decide +kernel
    · exact part_qjf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qjn
  · apply takeCell
    · decide +kernel
    · exact part_qjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qka : scan (.fork initial deck) 15 f_qka 3 116 1700 = true := by decide +kernel
theorem part_qkc : scan (.fork initial deck) 15 f_qkc 3 316 1702 = true := by decide +kernel
theorem part_qkk : scan (.fork initial deck) 15 f_qkk 3 1116 1710 = true := by decide +kernel
theorem part_qkm : scan (.fork initial deck) 15 f_qkm 3 1316 1712 = true := by decide +kernel
theorem part_qko : scan (.fork initial deck) 15 f_qko 3 1516 1714 = true := by decide +kernel
theorem part_qkq : scan (.fork initial deck) 15 f_qkq 3 1716 1716 = true := by decide +kernel
theorem part_qkr : scan (.fork initial deck) 15 f_qkr 3 1816 1717 = true := by decide +kernel
theorem part_qks : scan (.fork initial deck) 15 f_qks 3 1916 1718 = true := by decide +kernel
theorem part_qk : scan (.fork initial deck) 16 f_qk 2 116 170 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qkq
  · apply takeCell
    · decide +kernel
    · exact part_qkr
  · apply takeCell
    · decide +kernel
    · exact part_qks

theorem part_qli : scan (.fork initial deck) 15 f_qli 3 926 1718 = true := by decide +kernel
theorem part_qlj : scan (.fork initial deck) 15 f_qlj 3 1026 1719 = true := by decide +kernel
theorem part_qlk : scan (.fork initial deck) 15 f_qlk 3 1126 1720 = true := by decide +kernel
theorem part_qlmd : scan (.fork initial deck) 14 f_qlmd 4 4326 17223 = true := by decide +kernel
theorem part_qlme : scan (.fork initial deck) 14 f_qlme 4 5326 17224 = true := by decide +kernel
theorem part_qlmf : scan (.fork initial deck) 14 f_qlmf 4 6326 17225 = true := by decide +kernel
theorem part_qlmg : scan (.fork initial deck) 14 f_qlmg 4 7326 17226 = true := by decide +kernel
theorem part_qlml : scan (.fork initial deck) 14 f_qlml 4 12326 17231 = true := by decide +kernel
theorem part_qlm : scan (.fork initial deck) 15 f_qlm 3 1326 1722 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qlmd
  · apply takeCell
    · decide +kernel
    · exact part_qlme
  · apply takeCell
    · decide +kernel
    · exact part_qlmf
  · apply takeCell
    · decide +kernel
    · exact part_qlmg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qlml
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qln : scan (.fork initial deck) 15 f_qln 3 1426 1723 = true := by decide +kernel
theorem part_qlo : scan (.fork initial deck) 15 f_qlo 3 1526 1724 = true := by decide +kernel
theorem part_qlp : scan (.fork initial deck) 15 f_qlp 3 1626 1725 = true := by decide +kernel
theorem part_ql : scan (.fork initial deck) 16 f_ql 2 126 171 = true := by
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
    · exact part_qli
  · apply takeCell
    · decide +kernel
    · exact part_qlj
  · apply takeCell
    · decide +kernel
    · exact part_qlk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qlm
  · apply takeCell
    · decide +kernel
    · exact part_qln
  · apply takeCell
    · decide +kernel
    · exact part_qlo
  · apply takeCell
    · decide +kernel
    · exact part_qlp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qma : scan (.fork initial deck) 15 f_qma 3 136 1720 = true := by decide +kernel
theorem part_qmb : scan (.fork initial deck) 15 f_qmb 3 236 1721 = true := by decide +kernel
theorem part_qmc : scan (.fork initial deck) 15 f_qmc 3 336 1722 = true := by decide +kernel
theorem part_qme : scan (.fork initial deck) 15 f_qme 3 536 1724 = true := by decide +kernel
theorem part_qmh : scan (.fork initial deck) 15 f_qmh 3 836 1727 = true := by decide +kernel
theorem part_qmi : scan (.fork initial deck) 15 f_qmi 3 936 1728 = true := by decide +kernel
theorem part_qmja : scan (.fork initial deck) 14 f_qmja 4 1036 17290 = true := by decide +kernel
theorem part_qmjb : scan (.fork initial deck) 14 f_qmjb 4 2036 17291 = true := by decide +kernel
theorem part_qmjj : scan (.fork initial deck) 14 f_qmjj 4 10036 17299 = true := by decide +kernel
theorem part_qmjn : scan (.fork initial deck) 14 f_qmjn 4 14036 17303 = true := by decide +kernel
theorem part_qmjr : scan (.fork initial deck) 14 f_qmjr 4 18036 17307 = true := by decide +kernel
theorem part_qmj : scan (.fork initial deck) 15 f_qmj 3 1036 1729 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qmja
  · apply takeCell
    · decide +kernel
    · exact part_qmjb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qmjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qmjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qmjr
  · decide +kernel

theorem part_qmk : scan (.fork initial deck) 15 f_qmk 3 1136 1730 = true := by decide +kernel
theorem part_qmm : scan (.fork initial deck) 15 f_qmm 3 1336 1732 = true := by decide +kernel
theorem part_qmq : scan (.fork initial deck) 15 f_qmq 3 1736 1736 = true := by decide +kernel
theorem part_qmr : scan (.fork initial deck) 15 f_qmr 3 1836 1737 = true := by decide +kernel
theorem part_qms : scan (.fork initial deck) 15 f_qms 3 1936 1738 = true := by decide +kernel
theorem part_qm : scan (.fork initial deck) 16 f_qm 2 136 172 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qma
  · apply takeCell
    · decide +kernel
    · exact part_qmb
  · apply takeCell
    · decide +kernel
    · exact part_qmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qme
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qmh
  · apply takeCell
    · decide +kernel
    · exact part_qmi
  · apply takeCell
    · decide +kernel
    · exact part_qmj
  · apply takeCell
    · decide +kernel
    · exact part_qmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qmq
  · apply takeCell
    · decide +kernel
    · exact part_qmr
  · apply takeCell
    · decide +kernel
    · exact part_qms

theorem part_qna : scan (.fork initial deck) 15 f_qna 3 146 1730 = true := by decide +kernel
theorem part_qnb : scan (.fork initial deck) 15 f_qnb 3 246 1731 = true := by decide +kernel
theorem part_qnf : scan (.fork initial deck) 15 f_qnf 3 646 1735 = true := by decide +kernel
theorem part_qng : scan (.fork initial deck) 15 f_qng 3 746 1736 = true := by decide +kernel
theorem part_qnh : scan (.fork initial deck) 15 f_qnh 3 846 1737 = true := by decide +kernel
theorem part_qnib : scan (.fork initial deck) 14 f_qnib 4 1946 17381 = true := by decide +kernel
theorem part_qnic : scan (.fork initial deck) 14 f_qnic 4 2946 17382 = true := by decide +kernel
theorem part_qnig : scan (.fork initial deck) 14 f_qnig 4 6946 17386 = true := by decide +kernel
theorem part_qnik : scan (.fork initial deck) 14 f_qnik 4 10946 17390 = true := by decide +kernel
theorem part_qnil : scan (.fork initial deck) 14 f_qnil 4 11946 17391 = true := by decide +kernel
theorem part_qni : scan (.fork initial deck) 15 f_qni 3 946 1738 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnib
  · apply takeCell
    · decide +kernel
    · exact part_qnic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnig
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnik
  · apply takeCell
    · decide +kernel
    · exact part_qnil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qnj : scan (.fork initial deck) 15 f_qnj 3 1046 1739 = true := by decide +kernel
theorem part_qno : scan (.fork initial deck) 15 f_qno 3 1546 1744 = true := by decide +kernel
theorem part_qnp : scan (.fork initial deck) 15 f_qnp 3 1646 1745 = true := by decide +kernel
theorem part_qnqb : scan (.fork initial deck) 14 f_qnqb 4 2746 17461 = true := by decide +kernel
theorem part_qnqc : scan (.fork initial deck) 14 f_qnqc 4 3746 17462 = true := by decide +kernel
theorem part_qnqf : scan (.fork initial deck) 14 f_qnqf 4 6746 17465 = true := by decide +kernel
theorem part_qnqi : scan (.fork initial deck) 14 f_qnqi 4 9746 17468 = true := by decide +kernel
theorem part_qnqj : scan (.fork initial deck) 14 f_qnqj 4 10746 17469 = true := by decide +kernel
theorem part_qnqn : scan (.fork initial deck) 14 f_qnqn 4 14746 17473 = true := by decide +kernel
theorem part_qnqr : scan (.fork initial deck) 14 f_qnqr 4 18746 17477 = true := by decide +kernel
theorem part_qnqs : scan (.fork initial deck) 14 f_qnqs 4 19746 17478 = true := by decide +kernel
theorem part_qnq : scan (.fork initial deck) 15 f_qnq 3 1746 1746 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnqb
  · apply takeCell
    · decide +kernel
    · exact part_qnqc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnqf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnqi
  · apply takeCell
    · decide +kernel
    · exact part_qnqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnqn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnqr
  · apply takeCell
    · decide +kernel
    · exact part_qnqs

theorem part_qnrb : scan (.fork initial deck) 14 f_qnrb 4 2846 17471 = true := by decide +kernel
theorem part_qnrc : scan (.fork initial deck) 14 f_qnrc 4 3846 17472 = true := by decide +kernel
theorem part_qnrd : scan (.fork initial deck) 14 f_qnrd 4 4846 17473 = true := by decide +kernel
theorem part_qnrf : scan (.fork initial deck) 14 f_qnrf 4 6846 17475 = true := by decide +kernel
theorem part_qnrg : scan (.fork initial deck) 14 f_qnrg 4 7846 17476 = true := by decide +kernel
theorem part_qnrp : scan (.fork initial deck) 14 f_qnrp 4 16846 17485 = true := by decide +kernel
theorem part_qnr : scan (.fork initial deck) 15 f_qnr 3 1846 1747 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnrb
  · apply takeCell
    · decide +kernel
    · exact part_qnrc
  · apply takeCell
    · decide +kernel
    · exact part_qnrd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnrf
  · apply takeCell
    · decide +kernel
    · exact part_qnrg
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
    · exact part_qnrp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qn : scan (.fork initial deck) 16 f_qn 2 146 173 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qna
  · apply takeCell
    · decide +kernel
    · exact part_qnb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qnf
  · apply takeCell
    · decide +kernel
    · exact part_qng
  · apply takeCell
    · decide +kernel
    · exact part_qnh
  · apply takeCell
    · decide +kernel
    · exact part_qni
  · apply takeCell
    · decide +kernel
    · exact part_qnj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qno
  · apply takeCell
    · decide +kernel
    · exact part_qnp
  · apply takeCell
    · decide +kernel
    · exact part_qnq
  · apply takeCell
    · decide +kernel
    · exact part_qnr
  · decide +kernel

theorem part_qoa : scan (.fork initial deck) 15 f_qoa 3 156 1740 = true := by decide +kernel
theorem part_qob : scan (.fork initial deck) 15 f_qob 3 256 1741 = true := by decide +kernel
theorem part_qoc : scan (.fork initial deck) 15 f_qoc 3 356 1742 = true := by decide +kernel
theorem part_qod : scan (.fork initial deck) 15 f_qod 3 456 1743 = true := by decide +kernel
theorem part_qoe : scan (.fork initial deck) 15 f_qoe 3 556 1744 = true := by decide +kernel
theorem part_qog : scan (.fork initial deck) 15 f_qog 3 756 1746 = true := by decide +kernel
theorem part_qoj : scan (.fork initial deck) 15 f_qoj 3 1056 1749 = true := by decide +kernel
theorem part_qok : scan (.fork initial deck) 15 f_qok 3 1156 1750 = true := by decide +kernel
theorem part_qom : scan (.fork initial deck) 15 f_qom 3 1356 1752 = true := by decide +kernel
theorem part_qoo : scan (.fork initial deck) 15 f_qoo 3 1556 1754 = true := by decide +kernel
theorem part_qoq : scan (.fork initial deck) 15 f_qoq 3 1756 1756 = true := by decide +kernel
theorem part_qor : scan (.fork initial deck) 15 f_qor 3 1856 1757 = true := by decide +kernel
theorem part_qos : scan (.fork initial deck) 15 f_qos 3 1956 1758 = true := by decide +kernel
theorem part_qo : scan (.fork initial deck) 16 f_qo 2 156 174 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qoa
  · apply takeCell
    · decide +kernel
    · exact part_qob
  · apply takeCell
    · decide +kernel
    · exact part_qoc
  · apply takeCell
    · decide +kernel
    · exact part_qod
  · apply takeCell
    · decide +kernel
    · exact part_qoe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qoj
  · apply takeCell
    · decide +kernel
    · exact part_qok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qoq
  · apply takeCell
    · decide +kernel
    · exact part_qor
  · apply takeCell
    · decide +kernel
    · exact part_qos

theorem part_qpb : scan (.fork initial deck) 15 f_qpb 3 266 1751 = true := by decide +kernel
theorem part_qpc : scan (.fork initial deck) 15 f_qpc 3 366 1752 = true := by decide +kernel
theorem part_qpd : scan (.fork initial deck) 15 f_qpd 3 466 1753 = true := by decide +kernel
theorem part_qpe : scan (.fork initial deck) 15 f_qpe 3 566 1754 = true := by decide +kernel
theorem part_qpf : scan (.fork initial deck) 15 f_qpf 3 666 1755 = true := by decide +kernel
theorem part_qpg : scan (.fork initial deck) 15 f_qpg 3 766 1756 = true := by decide +kernel
theorem part_qph : scan (.fork initial deck) 15 f_qph 3 866 1757 = true := by decide +kernel
theorem part_qpi : scan (.fork initial deck) 15 f_qpi 3 966 1758 = true := by decide +kernel
theorem part_qpk : scan (.fork initial deck) 15 f_qpk 3 1166 1760 = true := by decide +kernel
theorem part_qpl : scan (.fork initial deck) 15 f_qpl 3 1266 1761 = true := by decide +kernel
theorem part_qpmp : scan (.fork initial deck) 14 f_qpmp 4 16366 17635 = true := by decide +kernel
theorem part_qpmr : scan (.fork initial deck) 14 f_qpmr 4 18366 17637 = true := by decide +kernel
theorem part_qpms : scan (.fork initial deck) 14 f_qpms 4 19366 17638 = true := by decide +kernel
theorem part_qpm : scan (.fork initial deck) 15 f_qpm 3 1366 1762 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part_qpmp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qpmr
  · apply takeCell
    · decide +kernel
    · exact part_qpms

theorem part_qpne : scan (.fork initial deck) 14 f_qpne 4 5466 17634 = true := by decide +kernel
theorem part_qpnfp : scan (.fork initial deck) 13 f_qpnfp 5 156466 176365 = true := by decide +kernel
theorem part_qpnf : scan (.fork initial deck) 14 f_qpnf 4 6466 17635 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part_qpnfp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qpng : scan (.fork initial deck) 14 f_qpng 4 7466 17636 = true := by decide +kernel
theorem part_qpnk : scan (.fork initial deck) 14 f_qpnk 4 11466 17640 = true := by decide +kernel
theorem part_qpn : scan (.fork initial deck) 15 f_qpn 3 1466 1763 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qpne
  · apply takeCell
    · decide +kernel
    · exact part_qpnf
  · apply takeCell
    · decide +kernel
    · exact part_qpng
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qpnk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qpo : scan (.fork initial deck) 15 f_qpo 3 1566 1764 = true := by decide +kernel
theorem part_qpp : scan (.fork initial deck) 15 f_qpp 3 1666 1765 = true := by decide +kernel
theorem part_qpq : scan (.fork initial deck) 15 f_qpq 3 1766 1766 = true := by decide +kernel
theorem part_qpra : scan (.fork initial deck) 14 f_qpra 4 1866 17670 = true := by decide +kernel
theorem part_qprb : scan (.fork initial deck) 14 f_qprb 4 2866 17671 = true := by decide +kernel
theorem part_qprg : scan (.fork initial deck) 14 f_qprg 4 7866 17676 = true := by decide +kernel
theorem part_qprh : scan (.fork initial deck) 14 f_qprh 4 8866 17677 = true := by decide +kernel
theorem part_qpri : scan (.fork initial deck) 14 f_qpri 4 9866 17678 = true := by decide +kernel
theorem part_qprj : scan (.fork initial deck) 14 f_qprj 4 10866 17679 = true := by decide +kernel
theorem part_qprk : scan (.fork initial deck) 14 f_qprk 4 11866 17680 = true := by decide +kernel
theorem part_qpr : scan (.fork initial deck) 15 f_qpr 3 1866 1767 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qpra
  · apply takeCell
    · decide +kernel
    · exact part_qprb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qprg
  · apply takeCell
    · decide +kernel
    · exact part_qprh
  · apply takeCell
    · decide +kernel
    · exact part_qpri
  · apply takeCell
    · decide +kernel
    · exact part_qprj
  · apply takeCell
    · decide +kernel
    · exact part_qprk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qp : scan (.fork initial deck) 16 f_qp 2 166 175 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qpb
  · apply takeCell
    · decide +kernel
    · exact part_qpc
  · apply takeCell
    · decide +kernel
    · exact part_qpd
  · apply takeCell
    · decide +kernel
    · exact part_qpe
  · apply takeCell
    · decide +kernel
    · exact part_qpf
  · apply takeCell
    · decide +kernel
    · exact part_qpg
  · apply takeCell
    · decide +kernel
    · exact part_qph
  · apply takeCell
    · decide +kernel
    · exact part_qpi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qpk
  · apply takeCell
    · decide +kernel
    · exact part_qpl
  · apply takeCell
    · decide +kernel
    · exact part_qpm
  · apply takeCell
    · decide +kernel
    · exact part_qpn
  · apply takeCell
    · decide +kernel
    · exact part_qpo
  · apply takeCell
    · decide +kernel
    · exact part_qpp
  · apply takeCell
    · decide +kernel
    · exact part_qpq
  · apply takeCell
    · decide +kernel
    · exact part_qpr
  · decide +kernel

theorem part_qqaa : scan (.fork initial deck) 14 f_qqaa 4 176 17600 = true := by decide +kernel
theorem part_qqab : scan (.fork initial deck) 14 f_qqab 4 1176 17601 = true := by decide +kernel
theorem part_qqac : scan (.fork initial deck) 14 f_qqac 4 2176 17602 = true := by decide +kernel
theorem part_qqae : scan (.fork initial deck) 14 f_qqae 4 4176 17604 = true := by decide +kernel
theorem part_qqag : scan (.fork initial deck) 14 f_qqag 4 6176 17606 = true := by decide +kernel
theorem part_qqai : scan (.fork initial deck) 14 f_qqai 4 8176 17608 = true := by decide +kernel
theorem part_qqak : scan (.fork initial deck) 14 f_qqak 4 10176 17610 = true := by decide +kernel
theorem part_qqam : scan (.fork initial deck) 14 f_qqam 4 12176 17612 = true := by decide +kernel
theorem part_qqan : scan (.fork initial deck) 14 f_qqan 4 13176 17613 = true := by decide +kernel
theorem part_qqao : scan (.fork initial deck) 14 f_qqao 4 14176 17614 = true := by decide +kernel
theorem part_qqap : scan (.fork initial deck) 14 f_qqap 4 15176 17615 = true := by decide +kernel
theorem part_qqaq : scan (.fork initial deck) 14 f_qqaq 4 16176 17616 = true := by decide +kernel
theorem part_qqar : scan (.fork initial deck) 14 f_qqar 4 17176 17617 = true := by decide +kernel
theorem part_qqas : scan (.fork initial deck) 14 f_qqas 4 18176 17618 = true := by decide +kernel
theorem part_qqa : scan (.fork initial deck) 15 f_qqa 3 176 1760 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqaa
  · apply takeCell
    · decide +kernel
    · exact part_qqab
  · apply takeCell
    · decide +kernel
    · exact part_qqac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqae
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqam
  · apply takeCell
    · decide +kernel
    · exact part_qqan
  · apply takeCell
    · decide +kernel
    · exact part_qqao
  · apply takeCell
    · decide +kernel
    · exact part_qqap
  · apply takeCell
    · decide +kernel
    · exact part_qqaq
  · apply takeCell
    · decide +kernel
    · exact part_qqar
  · apply takeCell
    · decide +kernel
    · exact part_qqas

theorem part_qqb : scan (.fork initial deck) 15 f_qqb 3 276 1761 = true := by decide +kernel
theorem part_qqca : scan (.fork initial deck) 14 f_qqca 4 376 17620 = true := by decide +kernel
theorem part_qqcc : scan (.fork initial deck) 14 f_qqcc 4 2376 17622 = true := by decide +kernel
theorem part_qqce : scan (.fork initial deck) 14 f_qqce 4 4376 17624 = true := by decide +kernel
theorem part_qqcg : scan (.fork initial deck) 14 f_qqcg 4 6376 17626 = true := by decide +kernel
theorem part_qqch : scan (.fork initial deck) 14 f_qqch 4 7376 17627 = true := by decide +kernel
theorem part_qqci : scan (.fork initial deck) 14 f_qqci 4 8376 17628 = true := by decide +kernel
theorem part_qqcj : scan (.fork initial deck) 14 f_qqcj 4 9376 17629 = true := by decide +kernel
theorem part_qqck : scan (.fork initial deck) 14 f_qqck 4 10376 17630 = true := by decide +kernel
theorem part_qqcl : scan (.fork initial deck) 14 f_qqcl 4 11376 17631 = true := by decide +kernel
theorem part_qqcn : scan (.fork initial deck) 14 f_qqcn 4 13376 17633 = true := by decide +kernel
theorem part_qqcq : scan (.fork initial deck) 14 f_qqcq 4 16376 17636 = true := by decide +kernel
theorem part_qqcr : scan (.fork initial deck) 14 f_qqcr 4 17376 17637 = true := by decide +kernel
theorem part_qqcs : scan (.fork initial deck) 14 f_qqcs 4 18376 17638 = true := by decide +kernel
theorem part_qqc : scan (.fork initial deck) 15 f_qqc 3 376 1762 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqcc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqcg
  · apply takeCell
    · decide +kernel
    · exact part_qqch
  · apply takeCell
    · decide +kernel
    · exact part_qqci
  · apply takeCell
    · decide +kernel
    · exact part_qqcj
  · apply takeCell
    · decide +kernel
    · exact part_qqck
  · apply takeCell
    · decide +kernel
    · exact part_qqcl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqcn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqcq
  · apply takeCell
    · decide +kernel
    · exact part_qqcr
  · apply takeCell
    · decide +kernel
    · exact part_qqcs

theorem part_qqdh : scan (.fork initial deck) 14 f_qqdh 4 7476 17637 = true := by decide +kernel
theorem part_qqdj : scan (.fork initial deck) 14 f_qqdj 4 9476 17639 = true := by decide +kernel
theorem part_qqdk : scan (.fork initial deck) 14 f_qqdk 4 10476 17640 = true := by decide +kernel
theorem part_qqd : scan (.fork initial deck) 15 f_qqd 3 476 1763 = true := by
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
    · exact part_qqdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqdj
  · apply takeCell
    · decide +kernel
    · exact part_qqdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qqee : scan (.fork initial deck) 14 f_qqee 4 4576 17644 = true := by decide +kernel
theorem part_qqeg : scan (.fork initial deck) 14 f_qqeg 4 6576 17646 = true := by decide +kernel
theorem part_qqei : scan (.fork initial deck) 14 f_qqei 4 8576 17648 = true := by decide +kernel
theorem part_qqej : scan (.fork initial deck) 14 f_qqej 4 9576 17649 = true := by decide +kernel
theorem part_qqek : scan (.fork initial deck) 14 f_qqek 4 10576 17650 = true := by decide +kernel
theorem part_qqem : scan (.fork initial deck) 14 f_qqem 4 12576 17652 = true := by decide +kernel
theorem part_qqe : scan (.fork initial deck) 15 f_qqe 3 576 1764 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqei
  · apply takeCell
    · decide +kernel
    · exact part_qqej
  · apply takeCell
    · decide +kernel
    · exact part_qqek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qqfa : scan (.fork initial deck) 14 f_qqfa 4 676 17650 = true := by decide +kernel
theorem part_qqfb : scan (.fork initial deck) 14 f_qqfb 4 1676 17651 = true := by decide +kernel
theorem part_qqfe : scan (.fork initial deck) 14 f_qqfe 4 4676 17654 = true := by decide +kernel
theorem part_qqff : scan (.fork initial deck) 14 f_qqff 4 5676 17655 = true := by decide +kernel
theorem part_qqfg : scan (.fork initial deck) 14 f_qqfg 4 6676 17656 = true := by decide +kernel
theorem part_qqfj : scan (.fork initial deck) 14 f_qqfj 4 9676 17659 = true := by decide +kernel
theorem part_qqfn : scan (.fork initial deck) 14 f_qqfn 4 13676 17663 = true := by decide +kernel
theorem part_qqfp : scan (.fork initial deck) 14 f_qqfp 4 15676 17665 = true := by decide +kernel
theorem part_qqfr : scan (.fork initial deck) 14 f_qqfr 4 17676 17667 = true := by decide +kernel
theorem part_qqf : scan (.fork initial deck) 15 f_qqf 3 676 1765 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqfa
  · apply takeCell
    · decide +kernel
    · exact part_qqfb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqfe
  · apply takeCell
    · decide +kernel
    · exact part_qqff
  · apply takeCell
    · decide +kernel
    · exact part_qqfg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqfn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqfp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqfr
  · decide +kernel

theorem part_qqgi : scan (.fork initial deck) 14 f_qqgi 4 8776 17668 = true := by decide +kernel
theorem part_qqgk : scan (.fork initial deck) 14 f_qqgk 4 10776 17670 = true := by decide +kernel
theorem part_qqgm : scan (.fork initial deck) 14 f_qqgm 4 12776 17672 = true := by decide +kernel
theorem part_qqgq : scan (.fork initial deck) 14 f_qqgq 4 16776 17676 = true := by decide +kernel
theorem part_qqgr : scan (.fork initial deck) 14 f_qqgr 4 17776 17677 = true := by decide +kernel
theorem part_qqg : scan (.fork initial deck) 15 f_qqg 3 776 1766 = true := by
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
    · exact part_qqgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqgq
  · apply takeCell
    · decide +kernel
    · exact part_qqgr
  · decide +kernel

theorem part_qqh : scan (.fork initial deck) 15 f_qqh 3 876 1767 = true := by decide +kernel
theorem part_qqia : scan (.fork initial deck) 14 f_qqia 4 976 17680 = true := by decide +kernel
theorem part_qqib : scan (.fork initial deck) 14 f_qqib 4 1976 17681 = true := by decide +kernel
theorem part_qqic : scan (.fork initial deck) 14 f_qqic 4 2976 17682 = true := by decide +kernel
theorem part_qqie : scan (.fork initial deck) 14 f_qqie 4 4976 17684 = true := by decide +kernel
theorem part_qqig : scan (.fork initial deck) 14 f_qqig 4 6976 17686 = true := by decide +kernel
theorem part_qqih : scan (.fork initial deck) 14 f_qqih 4 7976 17687 = true := by decide +kernel
theorem part_qqii : scan (.fork initial deck) 14 f_qqii 4 8976 17688 = true := by decide +kernel
theorem part_qqik : scan (.fork initial deck) 14 f_qqik 4 10976 17690 = true := by decide +kernel
theorem part_qqim : scan (.fork initial deck) 14 f_qqim 4 12976 17692 = true := by decide +kernel
theorem part_qqio : scan (.fork initial deck) 14 f_qqio 4 14976 17694 = true := by decide +kernel
theorem part_qqip : scan (.fork initial deck) 14 f_qqip 4 15976 17695 = true := by decide +kernel
theorem part_qqiq : scan (.fork initial deck) 14 f_qqiq 4 16976 17696 = true := by decide +kernel
theorem part_qqir : scan (.fork initial deck) 14 f_qqir 4 17976 17697 = true := by decide +kernel
theorem part_qqis : scan (.fork initial deck) 14 f_qqis 4 18976 17698 = true := by decide +kernel
theorem part_qqi : scan (.fork initial deck) 15 f_qqi 3 976 1768 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqia
  · apply takeCell
    · decide +kernel
    · exact part_qqib
  · apply takeCell
    · decide +kernel
    · exact part_qqic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqig
  · apply takeCell
    · decide +kernel
    · exact part_qqih
  · apply takeCell
    · decide +kernel
    · exact part_qqii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqio
  · apply takeCell
    · decide +kernel
    · exact part_qqip
  · apply takeCell
    · decide +kernel
    · exact part_qqiq
  · apply takeCell
    · decide +kernel
    · exact part_qqir
  · apply takeCell
    · decide +kernel
    · exact part_qqis

theorem part_qqjd : scan (.fork initial deck) 14 f_qqjd 4 4076 17693 = true := by decide +kernel
theorem part_qqjf : scan (.fork initial deck) 14 f_qqjf 4 6076 17695 = true := by decide +kernel
theorem part_qqjj : scan (.fork initial deck) 14 f_qqjj 4 10076 17699 = true := by decide +kernel
theorem part_qqjn : scan (.fork initial deck) 14 f_qqjn 4 14076 17703 = true := by decide +kernel
theorem part_qqjo : scan (.fork initial deck) 14 f_qqjo 4 15076 17704 = true := by decide +kernel
theorem part_qqj : scan (.fork initial deck) 15 f_qqj 3 1076 1769 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqjf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqjn
  · apply takeCell
    · decide +kernel
    · exact part_qqjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qqkc : scan (.fork initial deck) 14 f_qqkc 4 3176 17702 = true := by decide +kernel
theorem part_qqkj : scan (.fork initial deck) 14 f_qqkj 4 10176 17709 = true := by decide +kernel
theorem part_qqkk : scan (.fork initial deck) 14 f_qqkk 4 11176 17710 = true := by decide +kernel
theorem part_qqkm : scan (.fork initial deck) 14 f_qqkm 4 13176 17712 = true := by decide +kernel
theorem part_qqkn : scan (.fork initial deck) 14 f_qqkn 4 14176 17713 = true := by decide +kernel
theorem part_qqko : scan (.fork initial deck) 14 f_qqko 4 15176 17714 = true := by decide +kernel
theorem part_qqkq : scan (.fork initial deck) 14 f_qqkq 4 17176 17716 = true := by decide +kernel
theorem part_qqks : scan (.fork initial deck) 14 f_qqks 4 19176 17718 = true := by decide +kernel
theorem part_qqk : scan (.fork initial deck) 15 f_qqk 3 1176 1770 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqkj
  · apply takeCell
    · decide +kernel
    · exact part_qqkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqkm
  · apply takeCell
    · decide +kernel
    · exact part_qqkn
  · apply takeCell
    · decide +kernel
    · exact part_qqko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqkq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqks

theorem part_qql : scan (.fork initial deck) 15 f_qql 3 1276 1771 = true := by decide +kernel
theorem part_qqmk : scan (.fork initial deck) 14 f_qqmk 4 11376 17730 = true := by decide +kernel
theorem part_qqmm : scan (.fork initial deck) 14 f_qqmm 4 13376 17732 = true := by decide +kernel
theorem part_qqmn : scan (.fork initial deck) 14 f_qqmn 4 14376 17733 = true := by decide +kernel
theorem part_qqmo : scan (.fork initial deck) 14 f_qqmo 4 15376 17734 = true := by decide +kernel
theorem part_qqmp : scan (.fork initial deck) 14 f_qqmp 4 16376 17735 = true := by decide +kernel
theorem part_qqmq : scan (.fork initial deck) 14 f_qqmq 4 17376 17736 = true := by decide +kernel
theorem part_qqmr : scan (.fork initial deck) 14 f_qqmr 4 18376 17737 = true := by decide +kernel
theorem part_qqm : scan (.fork initial deck) 15 f_qqm 3 1376 1772 = true := by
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
    · exact part_qqmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqmm
  · apply takeCell
    · decide +kernel
    · exact part_qqmn
  · apply takeCell
    · decide +kernel
    · exact part_qqmo
  · apply takeCell
    · decide +kernel
    · exact part_qqmp
  · apply takeCell
    · decide +kernel
    · exact part_qqmq
  · apply takeCell
    · decide +kernel
    · exact part_qqmr
  · decide +kernel

theorem part_qqn : scan (.fork initial deck) 15 f_qqn 3 1476 1773 = true := by decide +kernel
theorem part_qqo : scan (.fork initial deck) 15 f_qqo 3 1576 1774 = true := by decide +kernel
theorem part_qqp : scan (.fork initial deck) 15 f_qqp 3 1676 1775 = true := by decide +kernel
theorem part_qqqa : scan (.fork initial deck) 14 f_qqqa 4 1776 17760 = true := by decide +kernel
theorem part_qqqm : scan (.fork initial deck) 14 f_qqqm 4 13776 17772 = true := by decide +kernel
theorem part_qqqqa : scan (.fork initial deck) 13 f_qqqqa 5 17776 177760 = true := by decide +kernel
theorem part_qqqqe : scan (.fork initial deck) 13 f_qqqqe 5 57776 177764 = true := by decide +kernel
theorem part_qqqqm : scan (.fork initial deck) 13 f_qqqqm 5 137776 177772 = true := by decide +kernel
theorem part_qqqqq : scan (.fork initial deck) 13 f_qqqqq 5 177776 177776 = true := by decide +kernel
theorem part_qqqqs : scan (.fork initial deck) 13 f_qqqqs 5 197776 177778 = true := by decide +kernel
theorem part_qqqq : scan (.fork initial deck) 14 f_qqqq 4 17776 17776 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqqqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqqqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqqqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqqqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqqqs

theorem part_qqqr : scan (.fork initial deck) 14 f_qqqr 4 18776 17777 = true := by decide +kernel
theorem part_qqqs : scan (.fork initial deck) 14 f_qqqs 4 19776 17778 = true := by decide +kernel
theorem part_qqq : scan (.fork initial deck) 15 f_qqq 3 1776 1776 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqqa
  · decide +kernel
  · decide +kernel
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
    · exact part_qqqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqqq
  · apply takeCell
    · decide +kernel
    · exact part_qqqr
  · apply takeCell
    · decide +kernel
    · exact part_qqqs

theorem part_qqrb : scan (.fork initial deck) 14 f_qqrb 4 2876 17771 = true := by decide +kernel
theorem part_qqrc : scan (.fork initial deck) 14 f_qqrc 4 3876 17772 = true := by decide +kernel
theorem part_qqre : scan (.fork initial deck) 14 f_qqre 4 5876 17774 = true := by decide +kernel
theorem part_qqrf : scan (.fork initial deck) 14 f_qqrf 4 6876 17775 = true := by decide +kernel
theorem part_qqrg : scan (.fork initial deck) 14 f_qqrg 4 7876 17776 = true := by decide +kernel
theorem part_qqrh : scan (.fork initial deck) 14 f_qqrh 4 8876 17777 = true := by decide +kernel
theorem part_qqrk : scan (.fork initial deck) 14 f_qqrk 4 11876 17780 = true := by decide +kernel
theorem part_qqrl : scan (.fork initial deck) 14 f_qqrl 4 12876 17781 = true := by decide +kernel
theorem part_qqrm : scan (.fork initial deck) 14 f_qqrm 4 13876 17782 = true := by decide +kernel
theorem part_qqrnf : scan (.fork initial deck) 13 f_qqrnf 5 64876 177835 = true := by decide +kernel
theorem part_qqrng : scan (.fork initial deck) 13 f_qqrng 5 74876 177836 = true := by decide +kernel
theorem part_qqrno : scan (.fork initial deck) 13 f_qqrno 5 154876 177844 = true := by decide +kernel
theorem part_qqrn : scan (.fork initial deck) 14 f_qqrn 4 14876 17783 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqrnf
  · apply takeCell
    · decide +kernel
    · exact part_qqrng
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqrno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qqrp : scan (.fork initial deck) 14 f_qqrp 4 16876 17785 = true := by decide +kernel
theorem part_qqrq : scan (.fork initial deck) 14 f_qqrq 4 17876 17786 = true := by decide +kernel
theorem part_qqrr : scan (.fork initial deck) 14 f_qqrr 4 18876 17787 = true := by decide +kernel
theorem part_qqr : scan (.fork initial deck) 15 f_qqr 3 1876 1777 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqrb
  · apply takeCell
    · decide +kernel
    · exact part_qqrc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqre
  · apply takeCell
    · decide +kernel
    · exact part_qqrf
  · apply takeCell
    · decide +kernel
    · exact part_qqrg
  · apply takeCell
    · decide +kernel
    · exact part_qqrh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqrk
  · apply takeCell
    · decide +kernel
    · exact part_qqrl
  · apply takeCell
    · decide +kernel
    · exact part_qqrm
  · apply takeCell
    · decide +kernel
    · exact part_qqrn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqrp
  · apply takeCell
    · decide +kernel
    · exact part_qqrq
  · apply takeCell
    · decide +kernel
    · exact part_qqrr
  · decide +kernel

theorem part_qqsa : scan (.fork initial deck) 14 f_qqsa 4 1976 17780 = true := by decide +kernel
theorem part_qqsg : scan (.fork initial deck) 14 f_qqsg 4 7976 17786 = true := by decide +kernel
theorem part_qqsi : scan (.fork initial deck) 14 f_qqsi 4 9976 17788 = true := by decide +kernel
theorem part_qqsj : scan (.fork initial deck) 14 f_qqsj 4 10976 17789 = true := by decide +kernel
theorem part_qqsk : scan (.fork initial deck) 14 f_qqsk 4 11976 17790 = true := by decide +kernel
theorem part_qqsm : scan (.fork initial deck) 14 f_qqsm 4 13976 17792 = true := by decide +kernel
theorem part_qqso : scan (.fork initial deck) 14 f_qqso 4 15976 17794 = true := by decide +kernel
theorem part_qqss : scan (.fork initial deck) 14 f_qqss 4 19976 17798 = true := by decide +kernel
theorem part_qqs : scan (.fork initial deck) 15 f_qqs 3 1976 1778 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqsa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqsg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqsi
  · apply takeCell
    · decide +kernel
    · exact part_qqsj
  · apply takeCell
    · decide +kernel
    · exact part_qqsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqso
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qqss

theorem part_qq : scan (.fork initial deck) 16 f_qq 2 176 176 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qqa
  · apply takeCell
    · decide +kernel
    · exact part_qqb
  · apply takeCell
    · decide +kernel
    · exact part_qqc
  · apply takeCell
    · decide +kernel
    · exact part_qqd
  · apply takeCell
    · decide +kernel
    · exact part_qqe
  · apply takeCell
    · decide +kernel
    · exact part_qqf
  · apply takeCell
    · decide +kernel
    · exact part_qqg
  · apply takeCell
    · decide +kernel
    · exact part_qqh
  · apply takeCell
    · decide +kernel
    · exact part_qqi
  · apply takeCell
    · decide +kernel
    · exact part_qqj
  · apply takeCell
    · decide +kernel
    · exact part_qqk
  · apply takeCell
    · decide +kernel
    · exact part_qql
  · apply takeCell
    · decide +kernel
    · exact part_qqm
  · apply takeCell
    · decide +kernel
    · exact part_qqn
  · apply takeCell
    · decide +kernel
    · exact part_qqo
  · apply takeCell
    · decide +kernel
    · exact part_qqp
  · apply takeCell
    · decide +kernel
    · exact part_qqq
  · apply takeCell
    · decide +kernel
    · exact part_qqr
  · apply takeCell
    · decide +kernel
    · exact part_qqs

theorem part_qraf : scan (.fork initial deck) 14 f_qraf 4 5186 17705 = true := by decide +kernel
theorem part_qrag : scan (.fork initial deck) 14 f_qrag 4 6186 17706 = true := by decide +kernel
theorem part_qrai : scan (.fork initial deck) 14 f_qrai 4 8186 17708 = true := by decide +kernel
theorem part_qraj : scan (.fork initial deck) 14 f_qraj 4 9186 17709 = true := by decide +kernel
theorem part_qran : scan (.fork initial deck) 14 f_qran 4 13186 17713 = true := by decide +kernel
theorem part_qrao : scan (.fork initial deck) 14 f_qrao 4 14186 17714 = true := by decide +kernel
theorem part_qrar : scan (.fork initial deck) 14 f_qrar 4 17186 17717 = true := by decide +kernel
theorem part_qra : scan (.fork initial deck) 15 f_qra 3 186 1770 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qraf
  · apply takeCell
    · decide +kernel
    · exact part_qrag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrai
  · apply takeCell
    · decide +kernel
    · exact part_qraj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qran
  · apply takeCell
    · decide +kernel
    · exact part_qrao
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrar
  · decide +kernel

theorem part_qrbb : scan (.fork initial deck) 14 f_qrbb 4 1286 17711 = true := by decide +kernel
theorem part_qrbf : scan (.fork initial deck) 14 f_qrbf 4 5286 17715 = true := by decide +kernel
theorem part_qrbj : scan (.fork initial deck) 14 f_qrbj 4 9286 17719 = true := by decide +kernel
theorem part_qrbo : scan (.fork initial deck) 14 f_qrbo 4 14286 17724 = true := by decide +kernel
theorem part_qrbr : scan (.fork initial deck) 14 f_qrbr 4 17286 17727 = true := by decide +kernel
theorem part_qrbs : scan (.fork initial deck) 14 f_qrbs 4 18286 17728 = true := by decide +kernel
theorem part_qrb : scan (.fork initial deck) 15 f_qrb 3 286 1771 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrbb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrbf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrbj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrbo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrbr
  · apply takeCell
    · decide +kernel
    · exact part_qrbs

theorem part_qrcc : scan (.fork initial deck) 14 f_qrcc 4 2386 17722 = true := by decide +kernel
theorem part_qrcd : scan (.fork initial deck) 14 f_qrcd 4 3386 17723 = true := by decide +kernel
theorem part_qrce : scan (.fork initial deck) 14 f_qrce 4 4386 17724 = true := by decide +kernel
theorem part_qrch : scan (.fork initial deck) 14 f_qrch 4 7386 17727 = true := by decide +kernel
theorem part_qrcj : scan (.fork initial deck) 14 f_qrcj 4 9386 17729 = true := by decide +kernel
theorem part_qrcq : scan (.fork initial deck) 14 f_qrcq 4 16386 17736 = true := by decide +kernel
theorem part_qrc : scan (.fork initial deck) 15 f_qrc 3 386 1772 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrcc
  · apply takeCell
    · decide +kernel
    · exact part_qrcd
  · apply takeCell
    · decide +kernel
    · exact part_qrce
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrch
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrcq
  · decide +kernel
  · decide +kernel

theorem part_qrd : scan (.fork initial deck) 15 f_qrd 3 486 1773 = true := by decide +kernel
theorem part_qre : scan (.fork initial deck) 15 f_qre 3 586 1774 = true := by decide +kernel
theorem part_qrf : scan (.fork initial deck) 15 f_qrf 3 686 1775 = true := by decide +kernel
theorem part_qrgb : scan (.fork initial deck) 14 f_qrgb 4 1786 17761 = true := by decide +kernel
theorem part_qrgc : scan (.fork initial deck) 14 f_qrgc 4 2786 17762 = true := by decide +kernel
theorem part_qrgd : scan (.fork initial deck) 14 f_qrgd 4 3786 17763 = true := by decide +kernel
theorem part_qrge : scan (.fork initial deck) 14 f_qrge 4 4786 17764 = true := by decide +kernel
theorem part_qrgg : scan (.fork initial deck) 14 f_qrgg 4 6786 17766 = true := by decide +kernel
theorem part_qrgj : scan (.fork initial deck) 14 f_qrgj 4 9786 17769 = true := by decide +kernel
theorem part_qrgk : scan (.fork initial deck) 14 f_qrgk 4 10786 17770 = true := by decide +kernel
theorem part_qrgl : scan (.fork initial deck) 14 f_qrgl 4 11786 17771 = true := by decide +kernel
theorem part_qrgm : scan (.fork initial deck) 14 f_qrgm 4 12786 17772 = true := by decide +kernel
theorem part_qrgp : scan (.fork initial deck) 14 f_qrgp 4 15786 17775 = true := by decide +kernel
theorem part_qrgs : scan (.fork initial deck) 14 f_qrgs 4 18786 17778 = true := by decide +kernel
theorem part_qrg : scan (.fork initial deck) 15 f_qrg 3 786 1776 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrgb
  · apply takeCell
    · decide +kernel
    · exact part_qrgc
  · apply takeCell
    · decide +kernel
    · exact part_qrgd
  · apply takeCell
    · decide +kernel
    · exact part_qrge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrgg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrgj
  · apply takeCell
    · decide +kernel
    · exact part_qrgk
  · apply takeCell
    · decide +kernel
    · exact part_qrgl
  · apply takeCell
    · decide +kernel
    · exact part_qrgm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrgp
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrgs

theorem part_qrhd : scan (.fork initial deck) 14 f_qrhd 4 3886 17773 = true := by decide +kernel
theorem part_qrhe : scan (.fork initial deck) 14 f_qrhe 4 4886 17774 = true := by decide +kernel
theorem part_qrhi : scan (.fork initial deck) 14 f_qrhi 4 8886 17778 = true := by decide +kernel
theorem part_qrhq : scan (.fork initial deck) 14 f_qrhq 4 16886 17786 = true := by decide +kernel
theorem part_qrh : scan (.fork initial deck) 15 f_qrh 3 886 1777 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrhd
  · apply takeCell
    · decide +kernel
    · exact part_qrhe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrhi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrhq
  · decide +kernel
  · decide +kernel

theorem part_qri : scan (.fork initial deck) 15 f_qri 3 986 1778 = true := by decide +kernel
theorem part_qrja : scan (.fork initial deck) 14 f_qrja 4 1086 17790 = true := by decide +kernel
theorem part_qrjc : scan (.fork initial deck) 14 f_qrjc 4 3086 17792 = true := by decide +kernel
theorem part_qrjg : scan (.fork initial deck) 14 f_qrjg 4 7086 17796 = true := by decide +kernel
theorem part_qrjh : scan (.fork initial deck) 14 f_qrjh 4 8086 17797 = true := by decide +kernel
theorem part_qrji : scan (.fork initial deck) 14 f_qrji 4 9086 17798 = true := by decide +kernel
theorem part_qrjj : scan (.fork initial deck) 14 f_qrjj 4 10086 17799 = true := by decide +kernel
theorem part_qrjn : scan (.fork initial deck) 14 f_qrjn 4 14086 17803 = true := by decide +kernel
theorem part_qrjo : scan (.fork initial deck) 14 f_qrjo 4 15086 17804 = true := by decide +kernel
theorem part_qrjp : scan (.fork initial deck) 14 f_qrjp 4 16086 17805 = true := by decide +kernel
theorem part_qrjr : scan (.fork initial deck) 14 f_qrjr 4 18086 17807 = true := by decide +kernel
theorem part_qrj : scan (.fork initial deck) 15 f_qrj 3 1086 1779 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qrja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrjc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrjg
  · apply takeCell
    · decide +kernel
    · exact part_qrjh
  · apply takeCell
    · decide +kernel
    · exact part_qrji
  · apply takeCell
    · decide +kernel
    · exact part_qrjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrjn
  · apply takeCell
    · decide +kernel
    · exact part_qrjo
  · apply takeCell
    · decide +kernel
    · exact part_qrjp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrjr
  · decide +kernel

theorem part_qrkcid : scan (.fork initial deck) 12 f_qrkcid 6 383186 1780283 = true := by decide +kernel
theorem part_qrkcin : scan (.fork initial deck) 12 f_qrkcin 6 1383186 1780293 = true := by decide +kernel
theorem part_qrkci : scan (.fork initial deck) 13 f_qrkci 5 83186 178028 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrkcid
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
    · exact part_qrkcin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qrkc : scan (.fork initial deck) 14 f_qrkc 4 3186 17802 = true := by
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
    · exact part_qrkci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qrkd : scan (.fork initial deck) 14 f_qrkd 4 4186 17803 = true := by decide +kernel
theorem part_qrkf : scan (.fork initial deck) 14 f_qrkf 4 6186 17805 = true := by decide +kernel
theorem part_qrki : scan (.fork initial deck) 14 f_qrki 4 9186 17808 = true := by decide +kernel
theorem part_qrkm : scan (.fork initial deck) 14 f_qrkm 4 13186 17812 = true := by decide +kernel
theorem part_qrk : scan (.fork initial deck) 15 f_qrk 3 1186 1780 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrkc
  · apply takeCell
    · decide +kernel
    · exact part_qrkd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrkf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrki
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qrla : scan (.fork initial deck) 14 f_qrla 4 1286 17810 = true := by decide +kernel
theorem part_qrld : scan (.fork initial deck) 14 f_qrld 4 4286 17813 = true := by decide +kernel
theorem part_qrle : scan (.fork initial deck) 14 f_qrle 4 5286 17814 = true := by decide +kernel
theorem part_qrlh : scan (.fork initial deck) 14 f_qrlh 4 8286 17817 = true := by decide +kernel
theorem part_qrli : scan (.fork initial deck) 14 f_qrli 4 9286 17818 = true := by decide +kernel
theorem part_qrlj : scan (.fork initial deck) 14 f_qrlj 4 10286 17819 = true := by decide +kernel
theorem part_qrlk : scan (.fork initial deck) 14 f_qrlk 4 11286 17820 = true := by decide +kernel
theorem part_qrl : scan (.fork initial deck) 15 f_qrl 3 1286 1781 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qrla
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrld
  · apply takeCell
    · decide +kernel
    · exact part_qrle
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrlh
  · apply takeCell
    · decide +kernel
    · exact part_qrli
  · apply takeCell
    · decide +kernel
    · exact part_qrlj
  · apply takeCell
    · decide +kernel
    · exact part_qrlk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qrmb : scan (.fork initial deck) 14 f_qrmb 4 2386 17821 = true := by decide +kernel
theorem part_qrmc : scan (.fork initial deck) 14 f_qrmc 4 3386 17822 = true := by decide +kernel
theorem part_qrmr : scan (.fork initial deck) 14 f_qrmr 4 18386 17837 = true := by decide +kernel
theorem part_qrm : scan (.fork initial deck) 15 f_qrm 3 1386 1782 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrmb
  · apply takeCell
    · decide +kernel
    · exact part_qrmc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_qrmr
  · decide +kernel

theorem part_qrnb : scan (.fork initial deck) 14 f_qrnb 4 2486 17831 = true := by decide +kernel
theorem part_qrnk : scan (.fork initial deck) 14 f_qrnk 4 11486 17840 = true := by decide +kernel
theorem part_qrnl : scan (.fork initial deck) 14 f_qrnl 4 12486 17841 = true := by decide +kernel
theorem part_qrnm : scan (.fork initial deck) 14 f_qrnm 4 13486 17842 = true := by decide +kernel
theorem part_qrnn : scan (.fork initial deck) 14 f_qrnn 4 14486 17843 = true := by decide +kernel
theorem part_qrno : scan (.fork initial deck) 14 f_qrno 4 15486 17844 = true := by decide +kernel
theorem part_qrnp : scan (.fork initial deck) 14 f_qrnp 4 16486 17845 = true := by decide +kernel
theorem part_qrnr : scan (.fork initial deck) 14 f_qrnr 4 18486 17847 = true := by decide +kernel
theorem part_qrns : scan (.fork initial deck) 14 f_qrns 4 19486 17848 = true := by decide +kernel
theorem part_qrn : scan (.fork initial deck) 15 f_qrn 3 1486 1783 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrnb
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
    · exact part_qrnk
  · apply takeCell
    · decide +kernel
    · exact part_qrnl
  · apply takeCell
    · decide +kernel
    · exact part_qrnm
  · apply takeCell
    · decide +kernel
    · exact part_qrnn
  · apply takeCell
    · decide +kernel
    · exact part_qrno
  · apply takeCell
    · decide +kernel
    · exact part_qrnp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrnr
  · apply takeCell
    · decide +kernel
    · exact part_qrns

theorem part_qro : scan (.fork initial deck) 15 f_qro 3 1586 1784 = true := by decide +kernel
theorem part_qrpa : scan (.fork initial deck) 14 f_qrpa 4 1686 17850 = true := by decide +kernel
theorem part_qrpc : scan (.fork initial deck) 14 f_qrpc 4 3686 17852 = true := by decide +kernel
theorem part_qrpd : scan (.fork initial deck) 14 f_qrpd 4 4686 17853 = true := by decide +kernel
theorem part_qrpe : scan (.fork initial deck) 14 f_qrpe 4 5686 17854 = true := by decide +kernel
theorem part_qrpf : scan (.fork initial deck) 14 f_qrpf 4 6686 17855 = true := by decide +kernel
theorem part_qrpga : scan (.fork initial deck) 13 f_qrpga 5 7686 178560 = true := by decide +kernel
theorem part_qrpgp : scan (.fork initial deck) 13 f_qrpgp 5 157686 178575 = true := by decide +kernel
theorem part_qrpgr : scan (.fork initial deck) 13 f_qrpgr 5 177686 178577 = true := by decide +kernel
theorem part_qrpgs : scan (.fork initial deck) 13 f_qrpgs 5 187686 178578 = true := by decide +kernel
theorem part_qrpg : scan (.fork initial deck) 14 f_qrpg 4 7686 17856 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qrpga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_qrpgp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrpgr
  · apply takeCell
    · decide +kernel
    · exact part_qrpgs

theorem part_qrph : scan (.fork initial deck) 14 f_qrph 4 8686 17857 = true := by decide +kernel
theorem part_qrpi : scan (.fork initial deck) 14 f_qrpi 4 9686 17858 = true := by decide +kernel
theorem part_qrpj : scan (.fork initial deck) 14 f_qrpj 4 10686 17859 = true := by decide +kernel
theorem part_qrpl : scan (.fork initial deck) 14 f_qrpl 4 12686 17861 = true := by decide +kernel
theorem part_qrpm : scan (.fork initial deck) 14 f_qrpm 4 13686 17862 = true := by decide +kernel
theorem part_qrpn : scan (.fork initial deck) 14 f_qrpn 4 14686 17863 = true := by decide +kernel
theorem part_qrpo : scan (.fork initial deck) 14 f_qrpo 4 15686 17864 = true := by decide +kernel
theorem part_qrpp : scan (.fork initial deck) 14 f_qrpp 4 16686 17865 = true := by decide +kernel
theorem part_qrp : scan (.fork initial deck) 15 f_qrp 3 1686 1785 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qrpa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrpc
  · apply takeCell
    · decide +kernel
    · exact part_qrpd
  · apply takeCell
    · decide +kernel
    · exact part_qrpe
  · apply takeCell
    · decide +kernel
    · exact part_qrpf
  · apply takeCell
    · decide +kernel
    · exact part_qrpg
  · apply takeCell
    · decide +kernel
    · exact part_qrph
  · apply takeCell
    · decide +kernel
    · exact part_qrpi
  · apply takeCell
    · decide +kernel
    · exact part_qrpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrpl
  · apply takeCell
    · decide +kernel
    · exact part_qrpm
  · apply takeCell
    · decide +kernel
    · exact part_qrpn
  · apply takeCell
    · decide +kernel
    · exact part_qrpo
  · apply takeCell
    · decide +kernel
    · exact part_qrpp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qrq : scan (.fork initial deck) 15 f_qrq 3 1786 1786 = true := by decide +kernel
theorem part_qrrb : scan (.fork initial deck) 14 f_qrrb 4 2886 17871 = true := by decide +kernel
theorem part_qrrc : scan (.fork initial deck) 14 f_qrrc 4 3886 17872 = true := by decide +kernel
theorem part_qrrd : scan (.fork initial deck) 14 f_qrrd 4 4886 17873 = true := by decide +kernel
theorem part_qrrg : scan (.fork initial deck) 14 f_qrrg 4 7886 17876 = true := by decide +kernel
theorem part_qrrp : scan (.fork initial deck) 14 f_qrrp 4 16886 17885 = true := by decide +kernel
theorem part_qrrq : scan (.fork initial deck) 14 f_qrrq 4 17886 17886 = true := by decide +kernel
theorem part_qrrr : scan (.fork initial deck) 14 f_qrrr 4 18886 17887 = true := by decide +kernel
theorem part_qrrs : scan (.fork initial deck) 14 f_qrrs 4 19886 17888 = true := by decide +kernel
theorem part_qrr : scan (.fork initial deck) 15 f_qrr 3 1886 1787 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrrb
  · apply takeCell
    · decide +kernel
    · exact part_qrrc
  · apply takeCell
    · decide +kernel
    · exact part_qrrd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qrrg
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
    · exact part_qrrp
  · apply takeCell
    · decide +kernel
    · exact part_qrrq
  · apply takeCell
    · decide +kernel
    · exact part_qrrr
  · apply takeCell
    · decide +kernel
    · exact part_qrrs

theorem part_qr : scan (.fork initial deck) 16 f_qr 2 186 177 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qra
  · apply takeCell
    · decide +kernel
    · exact part_qrb
  · apply takeCell
    · decide +kernel
    · exact part_qrc
  · apply takeCell
    · decide +kernel
    · exact part_qrd
  · apply takeCell
    · decide +kernel
    · exact part_qre
  · apply takeCell
    · decide +kernel
    · exact part_qrf
  · apply takeCell
    · decide +kernel
    · exact part_qrg
  · apply takeCell
    · decide +kernel
    · exact part_qrh
  · apply takeCell
    · decide +kernel
    · exact part_qri
  · apply takeCell
    · decide +kernel
    · exact part_qrj
  · apply takeCell
    · decide +kernel
    · exact part_qrk
  · apply takeCell
    · decide +kernel
    · exact part_qrl
  · apply takeCell
    · decide +kernel
    · exact part_qrm
  · apply takeCell
    · decide +kernel
    · exact part_qrn
  · apply takeCell
    · decide +kernel
    · exact part_qro
  · apply takeCell
    · decide +kernel
    · exact part_qrp
  · apply takeCell
    · decide +kernel
    · exact part_qrq
  · apply takeCell
    · decide +kernel
    · exact part_qrr
  · decide +kernel

theorem part_qsac : scan (.fork initial deck) 14 f_qsac 4 2196 17802 = true := by decide +kernel
theorem part_qsaf : scan (.fork initial deck) 14 f_qsaf 4 5196 17805 = true := by decide +kernel
theorem part_qsag : scan (.fork initial deck) 14 f_qsag 4 6196 17806 = true := by decide +kernel
theorem part_qsah : scan (.fork initial deck) 14 f_qsah 4 7196 17807 = true := by decide +kernel
theorem part_qsai : scan (.fork initial deck) 14 f_qsai 4 8196 17808 = true := by decide +kernel
theorem part_qsak : scan (.fork initial deck) 14 f_qsak 4 10196 17810 = true := by decide +kernel
theorem part_qsal : scan (.fork initial deck) 14 f_qsal 4 11196 17811 = true := by decide +kernel
theorem part_qsam : scan (.fork initial deck) 14 f_qsam 4 12196 17812 = true := by decide +kernel
theorem part_qsan : scan (.fork initial deck) 14 f_qsan 4 13196 17813 = true := by decide +kernel
theorem part_qsao : scan (.fork initial deck) 14 f_qsao 4 14196 17814 = true := by decide +kernel
theorem part_qsap : scan (.fork initial deck) 14 f_qsap 4 15196 17815 = true := by decide +kernel
theorem part_qsaq : scan (.fork initial deck) 14 f_qsaq 4 16196 17816 = true := by decide +kernel
theorem part_qsas : scan (.fork initial deck) 14 f_qsas 4 18196 17818 = true := by decide +kernel
theorem part_qsa : scan (.fork initial deck) 15 f_qsa 3 196 1780 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsac
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsaf
  · apply takeCell
    · decide +kernel
    · exact part_qsag
  · apply takeCell
    · decide +kernel
    · exact part_qsah
  · apply takeCell
    · decide +kernel
    · exact part_qsai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsak
  · apply takeCell
    · decide +kernel
    · exact part_qsal
  · apply takeCell
    · decide +kernel
    · exact part_qsam
  · apply takeCell
    · decide +kernel
    · exact part_qsan
  · apply takeCell
    · decide +kernel
    · exact part_qsao
  · apply takeCell
    · decide +kernel
    · exact part_qsap
  · apply takeCell
    · decide +kernel
    · exact part_qsaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsas

theorem part_qsb : scan (.fork initial deck) 15 f_qsb 3 296 1781 = true := by decide +kernel
theorem part_qsca : scan (.fork initial deck) 14 f_qsca 4 396 17820 = true := by decide +kernel
theorem part_qsce : scan (.fork initial deck) 14 f_qsce 4 4396 17824 = true := by decide +kernel
theorem part_qscg : scan (.fork initial deck) 14 f_qscg 4 6396 17826 = true := by decide +kernel
theorem part_qsch : scan (.fork initial deck) 14 f_qsch 4 7396 17827 = true := by decide +kernel
theorem part_qsck : scan (.fork initial deck) 14 f_qsck 4 10396 17830 = true := by decide +kernel
theorem part_qscm : scan (.fork initial deck) 14 f_qscm 4 12396 17832 = true := by decide +kernel
theorem part_qsco : scan (.fork initial deck) 14 f_qsco 4 14396 17834 = true := by decide +kernel
theorem part_qscpap : scan (.fork initial deck) 12 f_qscpap 6 1515396 1783515 = true := by decide +kernel
theorem part_qscpaq : scan (.fork initial deck) 12 f_qscpaq 6 1615396 1783516 = true := by decide +kernel
theorem part_qscpa : scan (.fork initial deck) 13 f_qscpa 5 15396 178350 = true := by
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
  · apply takeCell
    · decide +kernel
    · exact part_qscpap
  · apply takeCell
    · decide +kernel
    · exact part_qscpaq
  · decide +kernel
  · decide +kernel

theorem part_qscp : scan (.fork initial deck) 14 f_qscp 4 15396 17835 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qscpa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_qscq : scan (.fork initial deck) 14 f_qscq 4 16396 17836 = true := by decide +kernel
theorem part_qsc : scan (.fork initial deck) 15 f_qsc 3 396 1782 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qsca
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qscg
  · apply takeCell
    · decide +kernel
    · exact part_qsch
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsck
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qscm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsco
  · apply takeCell
    · decide +kernel
    · exact part_qscp
  · apply takeCell
    · decide +kernel
    · exact part_qscq
  · decide +kernel
  · decide +kernel

theorem part_qsd : scan (.fork initial deck) 15 f_qsd 3 496 1783 = true := by decide +kernel
theorem part_qseb : scan (.fork initial deck) 14 f_qseb 4 1596 17841 = true := by decide +kernel
theorem part_qsec : scan (.fork initial deck) 14 f_qsec 4 2596 17842 = true := by decide +kernel
theorem part_qsee : scan (.fork initial deck) 14 f_qsee 4 4596 17844 = true := by decide +kernel
theorem part_qseg : scan (.fork initial deck) 14 f_qseg 4 6596 17846 = true := by decide +kernel
theorem part_qsek : scan (.fork initial deck) 14 f_qsek 4 10596 17850 = true := by decide +kernel
theorem part_qsem : scan (.fork initial deck) 14 f_qsem 4 12596 17852 = true := by decide +kernel
theorem part_qses : scan (.fork initial deck) 14 f_qses 4 18596 17858 = true := by decide +kernel
theorem part_qse : scan (.fork initial deck) 15 f_qse 3 596 1784 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qseb
  · apply takeCell
    · decide +kernel
    · exact part_qsec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qseg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsem
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qses

theorem part_qsf : scan (.fork initial deck) 15 f_qsf 3 696 1785 = true := by decide +kernel
theorem part_qsgg : scan (.fork initial deck) 14 f_qsgg 4 6796 17866 = true := by decide +kernel
theorem part_qsgh : scan (.fork initial deck) 14 f_qsgh 4 7796 17867 = true := by decide +kernel
theorem part_qsgi : scan (.fork initial deck) 14 f_qsgi 4 8796 17868 = true := by decide +kernel
theorem part_qsgk : scan (.fork initial deck) 14 f_qsgk 4 10796 17870 = true := by decide +kernel
theorem part_qsgm : scan (.fork initial deck) 14 f_qsgm 4 12796 17872 = true := by decide +kernel
theorem part_qsgo : scan (.fork initial deck) 14 f_qsgo 4 14796 17874 = true := by decide +kernel
theorem part_qsgp : scan (.fork initial deck) 14 f_qsgp 4 15796 17875 = true := by decide +kernel
theorem part_qsgq : scan (.fork initial deck) 14 f_qsgq 4 16796 17876 = true := by decide +kernel
theorem part_qsg : scan (.fork initial deck) 15 f_qsg 3 796 1786 = true := by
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
    · exact part_qsgg
  · apply takeCell
    · decide +kernel
    · exact part_qsgh
  · apply takeCell
    · decide +kernel
    · exact part_qsgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsgm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsgo
  · apply takeCell
    · decide +kernel
    · exact part_qsgp
  · apply takeCell
    · decide +kernel
    · exact part_qsgq
  · decide +kernel
  · decide +kernel

theorem part_qsh : scan (.fork initial deck) 15 f_qsh 3 896 1787 = true := by decide +kernel
theorem part_qsi : scan (.fork initial deck) 15 f_qsi 3 996 1788 = true := by decide +kernel
theorem part_qsj : scan (.fork initial deck) 15 f_qsj 3 1096 1789 = true := by decide +kernel
theorem part_qskc : scan (.fork initial deck) 14 f_qskc 4 3196 17902 = true := by decide +kernel
theorem part_qskk : scan (.fork initial deck) 14 f_qskk 4 11196 17910 = true := by decide +kernel
theorem part_qskl : scan (.fork initial deck) 14 f_qskl 4 12196 17911 = true := by decide +kernel
theorem part_qskm : scan (.fork initial deck) 14 f_qskm 4 13196 17912 = true := by decide +kernel
theorem part_qsko : scan (.fork initial deck) 14 f_qsko 4 15196 17914 = true := by decide +kernel
theorem part_qskq : scan (.fork initial deck) 14 f_qskq 4 17196 17916 = true := by decide +kernel
theorem part_qsks : scan (.fork initial deck) 14 f_qsks 4 19196 17918 = true := by decide +kernel
theorem part_qsk : scan (.fork initial deck) 15 f_qsk 3 1196 1790 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qskc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qskk
  · apply takeCell
    · decide +kernel
    · exact part_qskl
  · apply takeCell
    · decide +kernel
    · exact part_qskm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qskq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsks

theorem part_qsl : scan (.fork initial deck) 15 f_qsl 3 1296 1791 = true := by decide +kernel
theorem part_qsmg : scan (.fork initial deck) 14 f_qsmg 4 7396 17926 = true := by decide +kernel
theorem part_qsmk : scan (.fork initial deck) 14 f_qsmk 4 11396 17930 = true := by decide +kernel
theorem part_qsmm : scan (.fork initial deck) 14 f_qsmm 4 13396 17932 = true := by decide +kernel
theorem part_qsmq : scan (.fork initial deck) 14 f_qsmq 4 17396 17936 = true := by decide +kernel
theorem part_qsms : scan (.fork initial deck) 14 f_qsms 4 19396 17938 = true := by decide +kernel
theorem part_qsm : scan (.fork initial deck) 15 f_qsm 3 1396 1792 = true := by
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
    · exact part_qsmg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsms

theorem part_qsn : scan (.fork initial deck) 15 f_qsn 3 1496 1793 = true := by decide +kernel
theorem part_qsoa : scan (.fork initial deck) 14 f_qsoa 4 1596 17940 = true := by decide +kernel
theorem part_qsob : scan (.fork initial deck) 14 f_qsob 4 2596 17941 = true := by decide +kernel
theorem part_qsoi : scan (.fork initial deck) 14 f_qsoi 4 9596 17948 = true := by decide +kernel
theorem part_qsok : scan (.fork initial deck) 14 f_qsok 4 11596 17950 = true := by decide +kernel
theorem part_qsol : scan (.fork initial deck) 14 f_qsol 4 12596 17951 = true := by decide +kernel
theorem part_qsom : scan (.fork initial deck) 14 f_qsom 4 13596 17952 = true := by decide +kernel
theorem part_qsoo : scan (.fork initial deck) 14 f_qsoo 4 15596 17954 = true := by decide +kernel
theorem part_qsop : scan (.fork initial deck) 14 f_qsop 4 16596 17955 = true := by decide +kernel
theorem part_qsoq : scan (.fork initial deck) 14 f_qsoq 4 17596 17956 = true := by decide +kernel
theorem part_qsor : scan (.fork initial deck) 14 f_qsor 4 18596 17957 = true := by decide +kernel
theorem part_qso : scan (.fork initial deck) 15 f_qso 3 1596 1794 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qsoa
  · apply takeCell
    · decide +kernel
    · exact part_qsob
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsok
  · apply takeCell
    · decide +kernel
    · exact part_qsol
  · apply takeCell
    · decide +kernel
    · exact part_qsom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsoo
  · apply takeCell
    · decide +kernel
    · exact part_qsop
  · apply takeCell
    · decide +kernel
    · exact part_qsoq
  · apply takeCell
    · decide +kernel
    · exact part_qsor
  · decide +kernel

theorem part_qsp : scan (.fork initial deck) 15 f_qsp 3 1696 1795 = true := by decide +kernel
theorem part_qsql : scan (.fork initial deck) 14 f_qsql 4 12796 17971 = true := by decide +kernel
theorem part_qsqm : scan (.fork initial deck) 14 f_qsqm 4 13796 17972 = true := by decide +kernel
theorem part_qsqn : scan (.fork initial deck) 14 f_qsqn 4 14796 17973 = true := by decide +kernel
theorem part_qsqq : scan (.fork initial deck) 14 f_qsqq 4 17796 17976 = true := by decide +kernel
theorem part_qsqs : scan (.fork initial deck) 14 f_qsqs 4 19796 17978 = true := by decide +kernel
theorem part_qsq : scan (.fork initial deck) 15 f_qsq 3 1796 1796 = true := by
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
    · exact part_qsql
  · apply takeCell
    · decide +kernel
    · exact part_qsqm
  · apply takeCell
    · decide +kernel
    · exact part_qsqn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsqs

theorem part_qsr : scan (.fork initial deck) 15 f_qsr 3 1896 1797 = true := by decide +kernel
theorem part_qssa : scan (.fork initial deck) 14 f_qssa 4 1996 17980 = true := by decide +kernel
theorem part_qssb : scan (.fork initial deck) 14 f_qssb 4 2996 17981 = true := by decide +kernel
theorem part_qssk : scan (.fork initial deck) 14 f_qssk 4 11996 17990 = true := by decide +kernel
theorem part_qssm : scan (.fork initial deck) 14 f_qssm 4 13996 17992 = true := by decide +kernel
theorem part_qsso : scan (.fork initial deck) 14 f_qsso 4 15996 17994 = true := by decide +kernel
theorem part_qssq : scan (.fork initial deck) 14 f_qssq 4 17996 17996 = true := by decide +kernel
theorem part_qss : scan (.fork initial deck) 15 f_qss 3 1996 1798 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qssa
  · apply takeCell
    · decide +kernel
    · exact part_qssb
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
    · exact part_qssk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qssm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qsso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_qssq
  · decide +kernel
  · decide +kernel

theorem part_qs : scan (.fork initial deck) 16 f_qs 2 196 178 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qsa
  · apply takeCell
    · decide +kernel
    · exact part_qsb
  · apply takeCell
    · decide +kernel
    · exact part_qsc
  · apply takeCell
    · decide +kernel
    · exact part_qsd
  · apply takeCell
    · decide +kernel
    · exact part_qse
  · apply takeCell
    · decide +kernel
    · exact part_qsf
  · apply takeCell
    · decide +kernel
    · exact part_qsg
  · apply takeCell
    · decide +kernel
    · exact part_qsh
  · apply takeCell
    · decide +kernel
    · exact part_qsi
  · apply takeCell
    · decide +kernel
    · exact part_qsj
  · apply takeCell
    · decide +kernel
    · exact part_qsk
  · apply takeCell
    · decide +kernel
    · exact part_qsl
  · apply takeCell
    · decide +kernel
    · exact part_qsm
  · apply takeCell
    · decide +kernel
    · exact part_qsn
  · apply takeCell
    · decide +kernel
    · exact part_qso
  · apply takeCell
    · decide +kernel
    · exact part_qsp
  · apply takeCell
    · decide +kernel
    · exact part_qsq
  · apply takeCell
    · decide +kernel
    · exact part_qsr
  · apply takeCell
    · decide +kernel
    · exact part_qss

theorem part_q : scan (.fork initial deck) 17 f_q 1 16 16 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_qa
  · apply takeCell
    · decide +kernel
    · exact part_qb
  · apply takeCell
    · decide +kernel
    · exact part_qc
  · apply takeCell
    · decide +kernel
    · exact part_qd
  · apply takeCell
    · decide +kernel
    · exact part_qe
  · apply takeCell
    · decide +kernel
    · exact part_qf
  · apply takeCell
    · decide +kernel
    · exact part_qg
  · apply takeCell
    · decide +kernel
    · exact part_qh
  · apply takeCell
    · decide +kernel
    · exact part_qi
  · apply takeCell
    · decide +kernel
    · exact part_qj
  · apply takeCell
    · decide +kernel
    · exact part_qk
  · apply takeCell
    · decide +kernel
    · exact part_ql
  · apply takeCell
    · decide +kernel
    · exact part_qm
  · apply takeCell
    · decide +kernel
    · exact part_qn
  · apply takeCell
    · decide +kernel
    · exact part_qo
  · apply takeCell
    · decide +kernel
    · exact part_qp
  · apply takeCell
    · decide +kernel
    · exact part_qq
  · apply takeCell
    · decide +kernel
    · exact part_qr
  · apply takeCell
    · decide +kernel
    · exact part_qs

end FourPhase.Prefix.Exacts
