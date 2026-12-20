import ExactTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Exacts
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_gaa : scan (.fork initial deck) 15 f_gaa 3 6 600 = true := by decide +kernel
theorem part_gab : scan (.fork initial deck) 15 f_gab 3 106 601 = true := by decide +kernel
theorem part_gac : scan (.fork initial deck) 15 f_gac 3 206 602 = true := by decide +kernel
theorem part_gae : scan (.fork initial deck) 15 f_gae 3 406 604 = true := by decide +kernel
theorem part_gag : scan (.fork initial deck) 15 f_gag 3 606 606 = true := by decide +kernel
theorem part_gai : scan (.fork initial deck) 15 f_gai 3 806 608 = true := by decide +kernel
theorem part_gak : scan (.fork initial deck) 15 f_gak 3 1006 610 = true := by decide +kernel
theorem part_gao : scan (.fork initial deck) 15 f_gao 3 1406 614 = true := by decide +kernel
theorem part_gas : scan (.fork initial deck) 15 f_gas 3 1806 618 = true := by decide +kernel
theorem part_ga : scan (.fork initial deck) 16 f_ga 2 6 60 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gaa
  · apply takeCell
    · decide +kernel
    · exact part_gab
  · apply takeCell
    · decide +kernel
    · exact part_gac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gae
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gas

theorem part_gb : scan (.fork initial deck) 16 f_gb 2 16 61 = true := by decide +kernel
theorem part_gca : scan (.fork initial deck) 15 f_gca 3 26 620 = true := by decide +kernel
theorem part_gccg : scan (.fork initial deck) 14 f_gccg 4 6226 6226 = true := by decide +kernel
theorem part_gcck : scan (.fork initial deck) 14 f_gcck 4 10226 6230 = true := by decide +kernel
theorem part_gccl : scan (.fork initial deck) 14 f_gccl 4 11226 6231 = true := by decide +kernel
theorem part_gccm : scan (.fork initial deck) 14 f_gccm 4 12226 6232 = true := by decide +kernel
theorem part_gcco : scan (.fork initial deck) 14 f_gcco 4 14226 6234 = true := by decide +kernel
theorem part_gccp : scan (.fork initial deck) 14 f_gccp 4 15226 6235 = true := by decide +kernel
theorem part_gccq : scan (.fork initial deck) 14 f_gccq 4 16226 6236 = true := by decide +kernel
theorem part_gccs : scan (.fork initial deck) 14 f_gccs 4 18226 6238 = true := by decide +kernel
theorem part_gcc : scan (.fork initial deck) 15 f_gcc 3 226 622 = true := by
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
    · exact part_gccg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcck
  · apply takeCell
    · decide +kernel
    · exact part_gccl
  · apply takeCell
    · decide +kernel
    · exact part_gccm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcco
  · apply takeCell
    · decide +kernel
    · exact part_gccp
  · apply takeCell
    · decide +kernel
    · exact part_gccq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gccs

theorem part_gcd : scan (.fork initial deck) 15 f_gcd 3 326 623 = true := by decide +kernel
theorem part_gce : scan (.fork initial deck) 15 f_gce 3 426 624 = true := by decide +kernel
theorem part_gcga : scan (.fork initial deck) 14 f_gcga 4 626 6260 = true := by decide +kernel
theorem part_gcgc : scan (.fork initial deck) 14 f_gcgc 4 2626 6262 = true := by decide +kernel
theorem part_gcgg : scan (.fork initial deck) 14 f_gcgg 4 6626 6266 = true := by decide +kernel
theorem part_gcgi : scan (.fork initial deck) 14 f_gcgi 4 8626 6268 = true := by decide +kernel
theorem part_gcgj : scan (.fork initial deck) 14 f_gcgj 4 9626 6269 = true := by decide +kernel
theorem part_gcgk : scan (.fork initial deck) 14 f_gcgk 4 10626 6270 = true := by decide +kernel
theorem part_gcgm : scan (.fork initial deck) 14 f_gcgm 4 12626 6272 = true := by decide +kernel
theorem part_gcgo : scan (.fork initial deck) 14 f_gcgo 4 14626 6274 = true := by decide +kernel
theorem part_gcgp : scan (.fork initial deck) 14 f_gcgp 4 15626 6275 = true := by decide +kernel
theorem part_gcgq : scan (.fork initial deck) 14 f_gcgq 4 16626 6276 = true := by decide +kernel
theorem part_gcgr : scan (.fork initial deck) 14 f_gcgr 4 17626 6277 = true := by decide +kernel
theorem part_gcg : scan (.fork initial deck) 15 f_gcg 3 626 626 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gcga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcgc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcgi
  · apply takeCell
    · decide +kernel
    · exact part_gcgj
  · apply takeCell
    · decide +kernel
    · exact part_gcgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcgm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcgo
  · apply takeCell
    · decide +kernel
    · exact part_gcgp
  · apply takeCell
    · decide +kernel
    · exact part_gcgq
  · apply takeCell
    · decide +kernel
    · exact part_gcgr
  · decide +kernel

theorem part_gch : scan (.fork initial deck) 15 f_gch 3 726 627 = true := by decide +kernel
theorem part_gci : scan (.fork initial deck) 15 f_gci 3 826 628 = true := by decide +kernel
theorem part_gcm : scan (.fork initial deck) 15 f_gcm 3 1226 632 = true := by decide +kernel
theorem part_gcq : scan (.fork initial deck) 15 f_gcq 3 1626 636 = true := by decide +kernel
theorem part_gc : scan (.fork initial deck) 16 f_gc 2 26 62 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcc
  · apply takeCell
    · decide +kernel
    · exact part_gcd
  · apply takeCell
    · decide +kernel
    · exact part_gce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcg
  · apply takeCell
    · decide +kernel
    · exact part_gch
  · apply takeCell
    · decide +kernel
    · exact part_gci
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gcq
  · decide +kernel
  · decide +kernel

theorem part_gda : scan (.fork initial deck) 15 f_gda 3 36 630 = true := by decide +kernel
theorem part_gdb : scan (.fork initial deck) 15 f_gdb 3 136 631 = true := by decide +kernel
theorem part_gdc : scan (.fork initial deck) 15 f_gdc 3 236 632 = true := by decide +kernel
theorem part_gdd : scan (.fork initial deck) 15 f_gdd 3 336 633 = true := by decide +kernel
theorem part_gde : scan (.fork initial deck) 15 f_gde 3 436 634 = true := by decide +kernel
theorem part_gdf : scan (.fork initial deck) 15 f_gdf 3 536 635 = true := by decide +kernel
theorem part_gdh : scan (.fork initial deck) 15 f_gdh 3 736 637 = true := by decide +kernel
theorem part_gdi : scan (.fork initial deck) 15 f_gdi 3 836 638 = true := by decide +kernel
theorem part_gdj : scan (.fork initial deck) 15 f_gdj 3 936 639 = true := by decide +kernel
theorem part_gdl : scan (.fork initial deck) 15 f_gdl 3 1136 641 = true := by decide +kernel
theorem part_gdm : scan (.fork initial deck) 15 f_gdm 3 1236 642 = true := by decide +kernel
theorem part_gdn : scan (.fork initial deck) 15 f_gdn 3 1336 643 = true := by decide +kernel
theorem part_gdo : scan (.fork initial deck) 15 f_gdo 3 1436 644 = true := by decide +kernel
theorem part_gdp : scan (.fork initial deck) 15 f_gdp 3 1536 645 = true := by decide +kernel
theorem part_gdqd : scan (.fork initial deck) 14 f_gdqd 4 4636 6463 = true := by decide +kernel
theorem part_gdqe : scan (.fork initial deck) 14 f_gdqe 4 5636 6464 = true := by decide +kernel
theorem part_gdqf : scan (.fork initial deck) 14 f_gdqf 4 6636 6465 = true := by decide +kernel
theorem part_gdqh : scan (.fork initial deck) 14 f_gdqh 4 8636 6467 = true := by decide +kernel
theorem part_gdqi : scan (.fork initial deck) 14 f_gdqi 4 9636 6468 = true := by decide +kernel
theorem part_gdqj : scan (.fork initial deck) 14 f_gdqj 4 10636 6469 = true := by decide +kernel
theorem part_gdqn : scan (.fork initial deck) 14 f_gdqn 4 14636 6473 = true := by decide +kernel
theorem part_gdq : scan (.fork initial deck) 15 f_gdq 3 1636 646 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdqd
  · apply takeCell
    · decide +kernel
    · exact part_gdqe
  · apply takeCell
    · decide +kernel
    · exact part_gdqf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdqh
  · apply takeCell
    · decide +kernel
    · exact part_gdqi
  · apply takeCell
    · decide +kernel
    · exact part_gdqj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdqn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gdrf : scan (.fork initial deck) 14 f_gdrf 4 6736 6475 = true := by decide +kernel
theorem part_gdrg : scan (.fork initial deck) 14 f_gdrg 4 7736 6476 = true := by decide +kernel
theorem part_gdri : scan (.fork initial deck) 14 f_gdri 4 9736 6478 = true := by decide +kernel
theorem part_gdrp : scan (.fork initial deck) 14 f_gdrp 4 16736 6485 = true := by decide +kernel
theorem part_gdrr : scan (.fork initial deck) 14 f_gdrr 4 18736 6487 = true := by decide +kernel
theorem part_gdrs : scan (.fork initial deck) 14 f_gdrs 4 19736 6488 = true := by decide +kernel
theorem part_gdr : scan (.fork initial deck) 15 f_gdr 3 1736 647 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdrf
  · apply takeCell
    · decide +kernel
    · exact part_gdrg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdri
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdrp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdrr
  · apply takeCell
    · decide +kernel
    · exact part_gdrs

theorem part_gd : scan (.fork initial deck) 16 f_gd 2 36 63 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gda
  · apply takeCell
    · decide +kernel
    · exact part_gdb
  · apply takeCell
    · decide +kernel
    · exact part_gdc
  · apply takeCell
    · decide +kernel
    · exact part_gdd
  · apply takeCell
    · decide +kernel
    · exact part_gde
  · apply takeCell
    · decide +kernel
    · exact part_gdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdh
  · apply takeCell
    · decide +kernel
    · exact part_gdi
  · apply takeCell
    · decide +kernel
    · exact part_gdj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gdl
  · apply takeCell
    · decide +kernel
    · exact part_gdm
  · apply takeCell
    · decide +kernel
    · exact part_gdn
  · apply takeCell
    · decide +kernel
    · exact part_gdo
  · apply takeCell
    · decide +kernel
    · exact part_gdp
  · apply takeCell
    · decide +kernel
    · exact part_gdq
  · apply takeCell
    · decide +kernel
    · exact part_gdr
  · decide +kernel

theorem part_gea : scan (.fork initial deck) 15 f_gea 3 46 640 = true := by decide +kernel
theorem part_geb : scan (.fork initial deck) 15 f_geb 3 146 641 = true := by decide +kernel
theorem part_geg : scan (.fork initial deck) 15 f_geg 3 646 646 = true := by decide +kernel
theorem part_gek : scan (.fork initial deck) 15 f_gek 3 1046 650 = true := by decide +kernel
theorem part_gem : scan (.fork initial deck) 15 f_gem 3 1246 652 = true := by decide +kernel
theorem part_geo : scan (.fork initial deck) 15 f_geo 3 1446 654 = true := by decide +kernel
theorem part_geq : scan (.fork initial deck) 15 f_geq 3 1646 656 = true := by decide +kernel
theorem part_ges : scan (.fork initial deck) 15 f_ges 3 1846 658 = true := by decide +kernel
theorem part_ge : scan (.fork initial deck) 16 f_ge 2 46 64 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gea
  · apply takeCell
    · decide +kernel
    · exact part_geb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_geg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_geo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_geq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ges

theorem part_gfa : scan (.fork initial deck) 15 f_gfa 3 56 650 = true := by decide +kernel
theorem part_gfb : scan (.fork initial deck) 15 f_gfb 3 156 651 = true := by decide +kernel
theorem part_gfc : scan (.fork initial deck) 15 f_gfc 3 256 652 = true := by decide +kernel
theorem part_gfe : scan (.fork initial deck) 15 f_gfe 3 456 654 = true := by decide +kernel
theorem part_gff : scan (.fork initial deck) 15 f_gff 3 556 655 = true := by decide +kernel
theorem part_gfg : scan (.fork initial deck) 15 f_gfg 3 656 656 = true := by decide +kernel
theorem part_gfi : scan (.fork initial deck) 15 f_gfi 3 856 658 = true := by decide +kernel
theorem part_gfja : scan (.fork initial deck) 14 f_gfja 4 956 6590 = true := by decide +kernel
theorem part_gfjc : scan (.fork initial deck) 14 f_gfjc 4 2956 6592 = true := by decide +kernel
theorem part_gfji : scan (.fork initial deck) 14 f_gfji 4 8956 6598 = true := by decide +kernel
theorem part_gfjj : scan (.fork initial deck) 14 f_gfjj 4 9956 6599 = true := by decide +kernel
theorem part_gfjp : scan (.fork initial deck) 14 f_gfjp 4 15956 6605 = true := by decide +kernel
theorem part_gfj : scan (.fork initial deck) 15 f_gfj 3 956 659 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gfja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfjc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfji
  · apply takeCell
    · decide +kernel
    · exact part_gfjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gfka : scan (.fork initial deck) 14 f_gfka 4 1056 6600 = true := by decide +kernel
theorem part_gfkb : scan (.fork initial deck) 14 f_gfkb 4 2056 6601 = true := by decide +kernel
theorem part_gfkc : scan (.fork initial deck) 14 f_gfkc 4 3056 6602 = true := by decide +kernel
theorem part_gfkd : scan (.fork initial deck) 14 f_gfkd 4 4056 6603 = true := by decide +kernel
theorem part_gfke : scan (.fork initial deck) 14 f_gfke 4 5056 6604 = true := by decide +kernel
theorem part_gfkf : scan (.fork initial deck) 14 f_gfkf 4 6056 6605 = true := by decide +kernel
theorem part_gfkh : scan (.fork initial deck) 14 f_gfkh 4 8056 6607 = true := by decide +kernel
theorem part_gfkj : scan (.fork initial deck) 14 f_gfkj 4 10056 6609 = true := by decide +kernel
theorem part_gfk : scan (.fork initial deck) 15 f_gfk 3 1056 660 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gfka
  · apply takeCell
    · decide +kernel
    · exact part_gfkb
  · apply takeCell
    · decide +kernel
    · exact part_gfkc
  · apply takeCell
    · decide +kernel
    · exact part_gfkd
  · apply takeCell
    · decide +kernel
    · exact part_gfke
  · apply takeCell
    · decide +kernel
    · exact part_gfkf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfkh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gflc : scan (.fork initial deck) 14 f_gflc 4 3156 6612 = true := by decide +kernel
theorem part_gflf : scan (.fork initial deck) 14 f_gflf 4 6156 6615 = true := by decide +kernel
theorem part_gflg : scan (.fork initial deck) 14 f_gflg 4 7156 6616 = true := by decide +kernel
theorem part_gflh : scan (.fork initial deck) 14 f_gflh 4 8156 6617 = true := by decide +kernel
theorem part_gfli : scan (.fork initial deck) 14 f_gfli 4 9156 6618 = true := by decide +kernel
theorem part_gflj : scan (.fork initial deck) 14 f_gflj 4 10156 6619 = true := by decide +kernel
theorem part_gflk : scan (.fork initial deck) 14 f_gflk 4 11156 6620 = true := by decide +kernel
theorem part_gfll : scan (.fork initial deck) 14 f_gfll 4 12156 6621 = true := by decide +kernel
theorem part_gfl : scan (.fork initial deck) 15 f_gfl 3 1156 661 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gflc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gflf
  · apply takeCell
    · decide +kernel
    · exact part_gflg
  · apply takeCell
    · decide +kernel
    · exact part_gflh
  · apply takeCell
    · decide +kernel
    · exact part_gfli
  · apply takeCell
    · decide +kernel
    · exact part_gflj
  · apply takeCell
    · decide +kernel
    · exact part_gflk
  · apply takeCell
    · decide +kernel
    · exact part_gfll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gfm : scan (.fork initial deck) 15 f_gfm 3 1256 662 = true := by decide +kernel
theorem part_gfnf : scan (.fork initial deck) 14 f_gfnf 4 6356 6635 = true := by decide +kernel
theorem part_gfng : scan (.fork initial deck) 14 f_gfng 4 7356 6636 = true := by decide +kernel
theorem part_gfni : scan (.fork initial deck) 14 f_gfni 4 9356 6638 = true := by decide +kernel
theorem part_gfnj : scan (.fork initial deck) 14 f_gfnj 4 10356 6639 = true := by decide +kernel
theorem part_gfnk : scan (.fork initial deck) 14 f_gfnk 4 11356 6640 = true := by decide +kernel
theorem part_gfn : scan (.fork initial deck) 15 f_gfn 3 1356 663 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfnf
  · apply takeCell
    · decide +kernel
    · exact part_gfng
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfni
  · apply takeCell
    · decide +kernel
    · exact part_gfnj
  · apply takeCell
    · decide +kernel
    · exact part_gfnk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gfog : scan (.fork initial deck) 14 f_gfog 4 7456 6646 = true := by decide +kernel
theorem part_gfoj : scan (.fork initial deck) 14 f_gfoj 4 10456 6649 = true := by decide +kernel
theorem part_gfok : scan (.fork initial deck) 14 f_gfok 4 11456 6650 = true := by decide +kernel
theorem part_gfom : scan (.fork initial deck) 14 f_gfom 4 13456 6652 = true := by decide +kernel
theorem part_gfoo : scan (.fork initial deck) 14 f_gfoo 4 15456 6654 = true := by decide +kernel
theorem part_gfo : scan (.fork initial deck) 15 f_gfo 3 1456 664 = true := by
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
    · exact part_gfog
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfoj
  · apply takeCell
    · decide +kernel
    · exact part_gfok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfoo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gfp : scan (.fork initial deck) 15 f_gfp 3 1556 665 = true := by decide +kernel
theorem part_gfqg : scan (.fork initial deck) 14 f_gfqg 4 7656 6666 = true := by decide +kernel
theorem part_gfqh : scan (.fork initial deck) 14 f_gfqh 4 8656 6667 = true := by decide +kernel
theorem part_gfqi : scan (.fork initial deck) 14 f_gfqi 4 9656 6668 = true := by decide +kernel
theorem part_gfqk : scan (.fork initial deck) 14 f_gfqk 4 11656 6670 = true := by decide +kernel
theorem part_gfqo : scan (.fork initial deck) 14 f_gfqo 4 15656 6674 = true := by decide +kernel
theorem part_gfq : scan (.fork initial deck) 15 f_gfq 3 1656 666 = true := by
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
    · exact part_gfqg
  · apply takeCell
    · decide +kernel
    · exact part_gfqh
  · apply takeCell
    · decide +kernel
    · exact part_gfqi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfqk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfqo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gfr : scan (.fork initial deck) 15 f_gfr 3 1756 667 = true := by decide +kernel
theorem part_gfs : scan (.fork initial deck) 15 f_gfs 3 1856 668 = true := by decide +kernel
theorem part_gf : scan (.fork initial deck) 16 f_gf 2 56 65 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gfa
  · apply takeCell
    · decide +kernel
    · exact part_gfb
  · apply takeCell
    · decide +kernel
    · exact part_gfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfe
  · apply takeCell
    · decide +kernel
    · exact part_gff
  · apply takeCell
    · decide +kernel
    · exact part_gfg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gfi
  · apply takeCell
    · decide +kernel
    · exact part_gfj
  · apply takeCell
    · decide +kernel
    · exact part_gfk
  · apply takeCell
    · decide +kernel
    · exact part_gfl
  · apply takeCell
    · decide +kernel
    · exact part_gfm
  · apply takeCell
    · decide +kernel
    · exact part_gfn
  · apply takeCell
    · decide +kernel
    · exact part_gfo
  · apply takeCell
    · decide +kernel
    · exact part_gfp
  · apply takeCell
    · decide +kernel
    · exact part_gfq
  · apply takeCell
    · decide +kernel
    · exact part_gfr
  · apply takeCell
    · decide +kernel
    · exact part_gfs

theorem part_gga : scan (.fork initial deck) 15 f_gga 3 66 660 = true := by decide +kernel
theorem part_ggbb : scan (.fork initial deck) 14 f_ggbb 4 1166 6611 = true := by decide +kernel
theorem part_ggbcc : scan (.fork initial deck) 13 f_ggbcc 5 22166 66122 = true := by decide +kernel
theorem part_ggbcf : scan (.fork initial deck) 13 f_ggbcf 5 52166 66125 = true := by decide +kernel
theorem part_ggbcg : scan (.fork initial deck) 13 f_ggbcg 5 62166 66126 = true := by decide +kernel
theorem part_ggbc : scan (.fork initial deck) 14 f_ggbc 4 2166 6612 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggbcc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggbcf
  · apply takeCell
    · decide +kernel
    · exact part_ggbcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggbd : scan (.fork initial deck) 14 f_ggbd 4 3166 6613 = true := by decide +kernel
theorem part_ggbe : scan (.fork initial deck) 14 f_ggbe 4 4166 6614 = true := by decide +kernel
theorem part_ggbg : scan (.fork initial deck) 14 f_ggbg 4 6166 6616 = true := by decide +kernel
theorem part_ggbh : scan (.fork initial deck) 14 f_ggbh 4 7166 6617 = true := by decide +kernel
theorem part_ggb : scan (.fork initial deck) 15 f_ggb 3 166 661 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggbb
  · apply takeCell
    · decide +kernel
    · exact part_ggbc
  · apply takeCell
    · decide +kernel
    · exact part_ggbd
  · apply takeCell
    · decide +kernel
    · exact part_ggbe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggbg
  · apply takeCell
    · decide +kernel
    · exact part_ggbh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggca : scan (.fork initial deck) 14 f_ggca 4 266 6620 = true := by decide +kernel
theorem part_ggcb : scan (.fork initial deck) 14 f_ggcb 4 1266 6621 = true := by decide +kernel
theorem part_ggcc : scan (.fork initial deck) 14 f_ggcc 4 2266 6622 = true := by decide +kernel
theorem part_ggcg : scan (.fork initial deck) 14 f_ggcg 4 6266 6626 = true := by decide +kernel
theorem part_ggck : scan (.fork initial deck) 14 f_ggck 4 10266 6630 = true := by decide +kernel
theorem part_ggc : scan (.fork initial deck) 15 f_ggc 3 266 662 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ggca
  · apply takeCell
    · decide +kernel
    · exact part_ggcb
  · apply takeCell
    · decide +kernel
    · exact part_ggcc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggcg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggdd : scan (.fork initial deck) 14 f_ggdd 4 3366 6633 = true := by decide +kernel
theorem part_ggde : scan (.fork initial deck) 14 f_ggde 4 4366 6634 = true := by decide +kernel
theorem part_ggdf : scan (.fork initial deck) 14 f_ggdf 4 5366 6635 = true := by decide +kernel
theorem part_ggdg : scan (.fork initial deck) 14 f_ggdg 4 6366 6636 = true := by decide +kernel
theorem part_ggdhe : scan (.fork initial deck) 13 f_ggdhe 5 47366 66374 = true := by decide +kernel
theorem part_ggdhh : scan (.fork initial deck) 13 f_ggdhh 5 77366 66377 = true := by decide +kernel
theorem part_ggdhi : scan (.fork initial deck) 13 f_ggdhi 5 87366 66378 = true := by decide +kernel
theorem part_ggdhk : scan (.fork initial deck) 13 f_ggdhk 5 107366 66380 = true := by decide +kernel
theorem part_ggdh : scan (.fork initial deck) 14 f_ggdh 4 7366 6637 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggdhe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggdhh
  · apply takeCell
    · decide +kernel
    · exact part_ggdhi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggdhk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggdi : scan (.fork initial deck) 14 f_ggdi 4 8366 6638 = true := by decide +kernel
theorem part_ggdj : scan (.fork initial deck) 14 f_ggdj 4 9366 6639 = true := by decide +kernel
theorem part_ggdk : scan (.fork initial deck) 14 f_ggdk 4 10366 6640 = true := by decide +kernel
theorem part_ggdl : scan (.fork initial deck) 14 f_ggdl 4 11366 6641 = true := by decide +kernel
theorem part_ggd : scan (.fork initial deck) 15 f_ggd 3 366 663 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggdd
  · apply takeCell
    · decide +kernel
    · exact part_ggde
  · apply takeCell
    · decide +kernel
    · exact part_ggdf
  · apply takeCell
    · decide +kernel
    · exact part_ggdg
  · apply takeCell
    · decide +kernel
    · exact part_ggdh
  · apply takeCell
    · decide +kernel
    · exact part_ggdi
  · apply takeCell
    · decide +kernel
    · exact part_ggdj
  · apply takeCell
    · decide +kernel
    · exact part_ggdk
  · apply takeCell
    · decide +kernel
    · exact part_ggdl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gged : scan (.fork initial deck) 14 f_gged 4 3466 6643 = true := by decide +kernel
theorem part_ggee : scan (.fork initial deck) 14 f_ggee 4 4466 6644 = true := by decide +kernel
theorem part_ggeg : scan (.fork initial deck) 14 f_ggeg 4 6466 6646 = true := by decide +kernel
theorem part_ggei : scan (.fork initial deck) 14 f_ggei 4 8466 6648 = true := by decide +kernel
theorem part_gge : scan (.fork initial deck) 15 f_gge 3 466 664 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gged
  · apply takeCell
    · decide +kernel
    · exact part_ggee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggff : scan (.fork initial deck) 14 f_ggff 4 5566 6655 = true := by decide +kernel
theorem part_ggfg : scan (.fork initial deck) 14 f_ggfg 4 6566 6656 = true := by decide +kernel
theorem part_ggfh : scan (.fork initial deck) 14 f_ggfh 4 7566 6657 = true := by decide +kernel
theorem part_ggfi : scan (.fork initial deck) 14 f_ggfi 4 8566 6658 = true := by decide +kernel
theorem part_ggfl : scan (.fork initial deck) 14 f_ggfl 4 11566 6661 = true := by decide +kernel
theorem part_ggfm : scan (.fork initial deck) 14 f_ggfm 4 12566 6662 = true := by decide +kernel
theorem part_ggfo : scan (.fork initial deck) 14 f_ggfo 4 14566 6664 = true := by decide +kernel
theorem part_ggf : scan (.fork initial deck) 15 f_ggf 3 566 665 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggff
  · apply takeCell
    · decide +kernel
    · exact part_ggfg
  · apply takeCell
    · decide +kernel
    · exact part_ggfh
  · apply takeCell
    · decide +kernel
    · exact part_ggfi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggfl
  · apply takeCell
    · decide +kernel
    · exact part_ggfm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggga : scan (.fork initial deck) 14 f_ggga 4 666 6660 = true := by decide +kernel
theorem part_gggg : scan (.fork initial deck) 14 f_gggg 4 6666 6666 = true := by decide +kernel
theorem part_gggh : scan (.fork initial deck) 14 f_gggh 4 7666 6667 = true := by decide +kernel
theorem part_gggi : scan (.fork initial deck) 14 f_gggi 4 8666 6668 = true := by decide +kernel
theorem part_gggj : scan (.fork initial deck) 14 f_gggj 4 9666 6669 = true := by decide +kernel
theorem part_gggo : scan (.fork initial deck) 14 f_gggo 4 14666 6674 = true := by decide +kernel
theorem part_ggg : scan (.fork initial deck) 15 f_ggg 3 666 666 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ggga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gggg
  · apply takeCell
    · decide +kernel
    · exact part_gggh
  · apply takeCell
    · decide +kernel
    · exact part_gggi
  · apply takeCell
    · decide +kernel
    · exact part_gggj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gggo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gghb : scan (.fork initial deck) 14 f_gghb 4 1766 6671 = true := by decide +kernel
theorem part_gghh : scan (.fork initial deck) 14 f_gghh 4 7766 6677 = true := by decide +kernel
theorem part_gghi : scan (.fork initial deck) 14 f_gghi 4 8766 6678 = true := by decide +kernel
theorem part_gghk : scan (.fork initial deck) 14 f_gghk 4 10766 6680 = true := by decide +kernel
theorem part_ggho : scan (.fork initial deck) 14 f_ggho 4 14766 6684 = true := by decide +kernel
theorem part_gghp : scan (.fork initial deck) 14 f_gghp 4 15766 6685 = true := by decide +kernel
theorem part_ggh : scan (.fork initial deck) 15 f_ggh 3 766 667 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gghb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gghh
  · apply takeCell
    · decide +kernel
    · exact part_gghi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gghk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggho
  · apply takeCell
    · decide +kernel
    · exact part_gghp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ggii : scan (.fork initial deck) 14 f_ggii 4 8866 6688 = true := by decide +kernel
theorem part_ggij : scan (.fork initial deck) 14 f_ggij 4 9866 6689 = true := by decide +kernel
theorem part_ggio : scan (.fork initial deck) 14 f_ggio 4 14866 6694 = true := by decide +kernel
theorem part_ggiq : scan (.fork initial deck) 14 f_ggiq 4 16866 6696 = true := by decide +kernel
theorem part_ggi : scan (.fork initial deck) 15 f_ggi 3 866 668 = true := by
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
    · exact part_ggii
  · apply takeCell
    · decide +kernel
    · exact part_ggij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggiq
  · decide +kernel
  · decide +kernel

theorem part_ggj : scan (.fork initial deck) 15 f_ggj 3 966 669 = true := by decide +kernel
theorem part_ggk : scan (.fork initial deck) 15 f_ggk 3 1066 670 = true := by decide +kernel
theorem part_ggo : scan (.fork initial deck) 15 f_ggo 3 1466 674 = true := by decide +kernel
theorem part_ggp : scan (.fork initial deck) 15 f_ggp 3 1566 675 = true := by decide +kernel
theorem part_ggq : scan (.fork initial deck) 15 f_ggq 3 1666 676 = true := by decide +kernel
theorem part_ggr : scan (.fork initial deck) 15 f_ggr 3 1766 677 = true := by decide +kernel
theorem part_gg : scan (.fork initial deck) 16 f_gg 2 66 66 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gga
  · apply takeCell
    · decide +kernel
    · exact part_ggb
  · apply takeCell
    · decide +kernel
    · exact part_ggc
  · apply takeCell
    · decide +kernel
    · exact part_ggd
  · apply takeCell
    · decide +kernel
    · exact part_gge
  · apply takeCell
    · decide +kernel
    · exact part_ggf
  · apply takeCell
    · decide +kernel
    · exact part_ggg
  · apply takeCell
    · decide +kernel
    · exact part_ggh
  · apply takeCell
    · decide +kernel
    · exact part_ggi
  · apply takeCell
    · decide +kernel
    · exact part_ggj
  · apply takeCell
    · decide +kernel
    · exact part_ggk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ggo
  · apply takeCell
    · decide +kernel
    · exact part_ggp
  · apply takeCell
    · decide +kernel
    · exact part_ggq
  · apply takeCell
    · decide +kernel
    · exact part_ggr
  · decide +kernel

theorem part_ghaq : scan (.fork initial deck) 14 f_ghaq 4 16076 6716 = true := by decide +kernel
theorem part_ghasje : scan (.fork initial deck) 12 f_ghasje 6 508076 671894 = true := by decide +kernel
theorem part_ghasjg : scan (.fork initial deck) 12 f_ghasjg 6 708076 671896 = true := by decide +kernel
theorem part_ghasjh : scan (.fork initial deck) 12 f_ghasjh 6 808076 671897 = true := by decide +kernel
theorem part_ghasj : scan (.fork initial deck) 13 f_ghasj 5 108076 67189 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghasje
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghasjg
  · apply takeCell
    · decide +kernel
    · exact part_ghasjh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ghas : scan (.fork initial deck) 14 f_ghas 4 18076 6718 = true := by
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
    · exact part_ghasj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gha : scan (.fork initial deck) 15 f_gha 3 76 670 = true := by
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
    · exact part_ghaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghas

theorem part_ghb : scan (.fork initial deck) 15 f_ghb 3 176 671 = true := by decide +kernel
theorem part_ghd : scan (.fork initial deck) 15 f_ghd 3 376 673 = true := by decide +kernel
theorem part_ghf : scan (.fork initial deck) 15 f_ghf 3 576 675 = true := by decide +kernel
theorem part_ghh : scan (.fork initial deck) 15 f_ghh 3 776 677 = true := by decide +kernel
theorem part_ghih : scan (.fork initial deck) 14 f_ghih 4 7876 6787 = true := by decide +kernel
theorem part_ghil : scan (.fork initial deck) 14 f_ghil 4 11876 6791 = true := by decide +kernel
theorem part_ghim : scan (.fork initial deck) 14 f_ghim 4 12876 6792 = true := by decide +kernel
theorem part_ghin : scan (.fork initial deck) 14 f_ghin 4 13876 6793 = true := by decide +kernel
theorem part_ghip : scan (.fork initial deck) 14 f_ghip 4 15876 6795 = true := by decide +kernel
theorem part_ghi : scan (.fork initial deck) 15 f_ghi 3 876 678 = true := by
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
    · exact part_ghih
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghil
  · apply takeCell
    · decide +kernel
    · exact part_ghim
  · apply takeCell
    · decide +kernel
    · exact part_ghin
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghip
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ghji : scan (.fork initial deck) 14 f_ghji 4 8976 6798 = true := by decide +kernel
theorem part_ghjj : scan (.fork initial deck) 14 f_ghjj 4 9976 6799 = true := by decide +kernel
theorem part_ghjm : scan (.fork initial deck) 14 f_ghjm 4 12976 6802 = true := by decide +kernel
theorem part_ghjo : scan (.fork initial deck) 14 f_ghjo 4 14976 6804 = true := by decide +kernel
theorem part_ghjp : scan (.fork initial deck) 14 f_ghjp 4 15976 6805 = true := by decide +kernel
theorem part_ghjq : scan (.fork initial deck) 14 f_ghjq 4 16976 6806 = true := by decide +kernel
theorem part_ghj : scan (.fork initial deck) 15 f_ghj 3 976 679 = true := by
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
    · exact part_ghji
  · apply takeCell
    · decide +kernel
    · exact part_ghjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghjm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghjo
  · apply takeCell
    · decide +kernel
    · exact part_ghjp
  · apply takeCell
    · decide +kernel
    · exact part_ghjq
  · decide +kernel
  · decide +kernel

theorem part_ghk : scan (.fork initial deck) 15 f_ghk 3 1076 680 = true := by decide +kernel
theorem part_gh : scan (.fork initial deck) 16 f_gh 2 76 67 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gha
  · apply takeCell
    · decide +kernel
    · exact part_ghb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ghh
  · apply takeCell
    · decide +kernel
    · exact part_ghi
  · apply takeCell
    · decide +kernel
    · exact part_ghj
  · apply takeCell
    · decide +kernel
    · exact part_ghk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gia : scan (.fork initial deck) 15 f_gia 3 86 680 = true := by decide +kernel
theorem part_gib : scan (.fork initial deck) 15 f_gib 3 186 681 = true := by decide +kernel
theorem part_gica : scan (.fork initial deck) 14 f_gica 4 286 6820 = true := by decide +kernel
theorem part_gicc : scan (.fork initial deck) 14 f_gicc 4 2286 6822 = true := by decide +kernel
theorem part_gicd : scan (.fork initial deck) 14 f_gicd 4 3286 6823 = true := by decide +kernel
theorem part_gice : scan (.fork initial deck) 14 f_gice 4 4286 6824 = true := by decide +kernel
theorem part_gicg : scan (.fork initial deck) 14 f_gicg 4 6286 6826 = true := by decide +kernel
theorem part_gich : scan (.fork initial deck) 14 f_gich 4 7286 6827 = true := by decide +kernel
theorem part_gici : scan (.fork initial deck) 14 f_gici 4 8286 6828 = true := by decide +kernel
theorem part_gicj : scan (.fork initial deck) 14 f_gicj 4 9286 6829 = true := by decide +kernel
theorem part_gicm : scan (.fork initial deck) 14 f_gicm 4 12286 6832 = true := by decide +kernel
theorem part_gicq : scan (.fork initial deck) 14 f_gicq 4 16286 6836 = true := by decide +kernel
theorem part_gic : scan (.fork initial deck) 15 f_gic 3 286 682 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gica
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gicc
  · apply takeCell
    · decide +kernel
    · exact part_gicd
  · apply takeCell
    · decide +kernel
    · exact part_gice
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gicg
  · apply takeCell
    · decide +kernel
    · exact part_gich
  · apply takeCell
    · decide +kernel
    · exact part_gici
  · apply takeCell
    · decide +kernel
    · exact part_gicj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gicm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gicq
  · decide +kernel
  · decide +kernel

theorem part_gidb : scan (.fork initial deck) 14 f_gidb 4 1386 6831 = true := by decide +kernel
theorem part_gidc : scan (.fork initial deck) 14 f_gidc 4 2386 6832 = true := by decide +kernel
theorem part_gidd : scan (.fork initial deck) 14 f_gidd 4 3386 6833 = true := by decide +kernel
theorem part_gide : scan (.fork initial deck) 14 f_gide 4 4386 6834 = true := by decide +kernel
theorem part_gidf : scan (.fork initial deck) 14 f_gidf 4 5386 6835 = true := by decide +kernel
theorem part_gidg : scan (.fork initial deck) 14 f_gidg 4 6386 6836 = true := by decide +kernel
theorem part_gidh : scan (.fork initial deck) 14 f_gidh 4 7386 6837 = true := by decide +kernel
theorem part_gidi : scan (.fork initial deck) 14 f_gidi 4 8386 6838 = true := by decide +kernel
theorem part_gidj : scan (.fork initial deck) 14 f_gidj 4 9386 6839 = true := by decide +kernel
theorem part_gidl : scan (.fork initial deck) 14 f_gidl 4 11386 6841 = true := by decide +kernel
theorem part_gid : scan (.fork initial deck) 15 f_gid 3 386 683 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gidb
  · apply takeCell
    · decide +kernel
    · exact part_gidc
  · apply takeCell
    · decide +kernel
    · exact part_gidd
  · apply takeCell
    · decide +kernel
    · exact part_gide
  · apply takeCell
    · decide +kernel
    · exact part_gidf
  · apply takeCell
    · decide +kernel
    · exact part_gidg
  · apply takeCell
    · decide +kernel
    · exact part_gidh
  · apply takeCell
    · decide +kernel
    · exact part_gidi
  · apply takeCell
    · decide +kernel
    · exact part_gidj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gidl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_giec : scan (.fork initial deck) 14 f_giec 4 2486 6842 = true := by decide +kernel
theorem part_giee : scan (.fork initial deck) 14 f_giee 4 4486 6844 = true := by decide +kernel
theorem part_gief : scan (.fork initial deck) 14 f_gief 4 5486 6845 = true := by decide +kernel
theorem part_gieh : scan (.fork initial deck) 14 f_gieh 4 7486 6847 = true := by decide +kernel
theorem part_gieo : scan (.fork initial deck) 14 f_gieo 4 14486 6854 = true := by decide +kernel
theorem part_gieq : scan (.fork initial deck) 14 f_gieq 4 16486 6856 = true := by decide +kernel
theorem part_gie : scan (.fork initial deck) 15 f_gie 3 486 684 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_giec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_giee
  · apply takeCell
    · decide +kernel
    · exact part_gief
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gieh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gieo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gieq
  · decide +kernel
  · decide +kernel

theorem part_gifd : scan (.fork initial deck) 14 f_gifd 4 3586 6853 = true := by decide +kernel
theorem part_gife : scan (.fork initial deck) 14 f_gife 4 4586 6854 = true := by decide +kernel
theorem part_giff : scan (.fork initial deck) 14 f_giff 4 5586 6855 = true := by decide +kernel
theorem part_gifg : scan (.fork initial deck) 14 f_gifg 4 6586 6856 = true := by decide +kernel
theorem part_gifj : scan (.fork initial deck) 14 f_gifj 4 9586 6859 = true := by decide +kernel
theorem part_gifk : scan (.fork initial deck) 14 f_gifk 4 10586 6860 = true := by decide +kernel
theorem part_gifl : scan (.fork initial deck) 14 f_gifl 4 11586 6861 = true := by decide +kernel
theorem part_gifm : scan (.fork initial deck) 14 f_gifm 4 12586 6862 = true := by decide +kernel
theorem part_gif : scan (.fork initial deck) 15 f_gif 3 586 685 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gifd
  · apply takeCell
    · decide +kernel
    · exact part_gife
  · apply takeCell
    · decide +kernel
    · exact part_giff
  · apply takeCell
    · decide +kernel
    · exact part_gifg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gifj
  · apply takeCell
    · decide +kernel
    · exact part_gifk
  · apply takeCell
    · decide +kernel
    · exact part_gifl
  · apply takeCell
    · decide +kernel
    · exact part_gifm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_giga : scan (.fork initial deck) 14 f_giga 4 686 6860 = true := by decide +kernel
theorem part_gigc : scan (.fork initial deck) 14 f_gigc 4 2686 6862 = true := by decide +kernel
theorem part_gigd : scan (.fork initial deck) 14 f_gigd 4 3686 6863 = true := by decide +kernel
theorem part_gigeb : scan (.fork initial deck) 13 f_gigeb 5 14686 68641 = true := by decide +kernel
theorem part_gigee : scan (.fork initial deck) 13 f_gigee 5 44686 68644 = true := by decide +kernel
theorem part_gigeg : scan (.fork initial deck) 13 f_gigeg 5 64686 68646 = true := by decide +kernel
theorem part_gigeh : scan (.fork initial deck) 13 f_gigeh 5 74686 68647 = true := by decide +kernel
theorem part_gigeo : scan (.fork initial deck) 13 f_gigeo 5 144686 68654 = true := by decide +kernel
theorem part_gige : scan (.fork initial deck) 14 f_gige 4 4686 6864 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gigeb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gigee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gigeg
  · apply takeCell
    · decide +kernel
    · exact part_gigeh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gigeo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gigf : scan (.fork initial deck) 14 f_gigf 4 5686 6865 = true := by decide +kernel
theorem part_gigg : scan (.fork initial deck) 14 f_gigg 4 6686 6866 = true := by decide +kernel
theorem part_gigh : scan (.fork initial deck) 14 f_gigh 4 7686 6867 = true := by decide +kernel
theorem part_gigi : scan (.fork initial deck) 14 f_gigi 4 8686 6868 = true := by decide +kernel
theorem part_gigj : scan (.fork initial deck) 14 f_gigj 4 9686 6869 = true := by decide +kernel
theorem part_gigm : scan (.fork initial deck) 14 f_gigm 4 12686 6872 = true := by decide +kernel
theorem part_gig : scan (.fork initial deck) 15 f_gig 3 686 686 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_giga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gigc
  · apply takeCell
    · decide +kernel
    · exact part_gigd
  · apply takeCell
    · decide +kernel
    · exact part_gige
  · apply takeCell
    · decide +kernel
    · exact part_gigf
  · apply takeCell
    · decide +kernel
    · exact part_gigg
  · apply takeCell
    · decide +kernel
    · exact part_gigh
  · apply takeCell
    · decide +kernel
    · exact part_gigi
  · apply takeCell
    · decide +kernel
    · exact part_gigj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gigm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gihb : scan (.fork initial deck) 14 f_gihb 4 1786 6871 = true := by decide +kernel
theorem part_gihd : scan (.fork initial deck) 14 f_gihd 4 3786 6873 = true := by decide +kernel
theorem part_gihf : scan (.fork initial deck) 14 f_gihf 4 5786 6875 = true := by decide +kernel
theorem part_gihg : scan (.fork initial deck) 14 f_gihg 4 6786 6876 = true := by decide +kernel
theorem part_gihh : scan (.fork initial deck) 14 f_gihh 4 7786 6877 = true := by decide +kernel
theorem part_gihi : scan (.fork initial deck) 14 f_gihi 4 8786 6878 = true := by decide +kernel
theorem part_gihje : scan (.fork initial deck) 13 f_gihje 5 49786 68794 = true := by decide +kernel
theorem part_gihjh : scan (.fork initial deck) 13 f_gihjh 5 79786 68797 = true := by decide +kernel
theorem part_gihj : scan (.fork initial deck) 14 f_gihj 4 9786 6879 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gihje
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gihjh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gihk : scan (.fork initial deck) 14 f_gihk 4 10786 6880 = true := by decide +kernel
theorem part_gihl : scan (.fork initial deck) 14 f_gihl 4 11786 6881 = true := by decide +kernel
theorem part_gihm : scan (.fork initial deck) 14 f_gihm 4 12786 6882 = true := by decide +kernel
theorem part_gihn : scan (.fork initial deck) 14 f_gihn 4 13786 6883 = true := by decide +kernel
theorem part_giho : scan (.fork initial deck) 14 f_giho 4 14786 6884 = true := by decide +kernel
theorem part_gihp : scan (.fork initial deck) 14 f_gihp 4 15786 6885 = true := by decide +kernel
theorem part_gih : scan (.fork initial deck) 15 f_gih 3 786 687 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gihb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gihd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gihf
  · apply takeCell
    · decide +kernel
    · exact part_gihg
  · apply takeCell
    · decide +kernel
    · exact part_gihh
  · apply takeCell
    · decide +kernel
    · exact part_gihi
  · apply takeCell
    · decide +kernel
    · exact part_gihj
  · apply takeCell
    · decide +kernel
    · exact part_gihk
  · apply takeCell
    · decide +kernel
    · exact part_gihl
  · apply takeCell
    · decide +kernel
    · exact part_gihm
  · apply takeCell
    · decide +kernel
    · exact part_gihn
  · apply takeCell
    · decide +kernel
    · exact part_giho
  · apply takeCell
    · decide +kernel
    · exact part_gihp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_giic : scan (.fork initial deck) 14 f_giic 4 2886 6882 = true := by decide +kernel
theorem part_giig : scan (.fork initial deck) 14 f_giig 4 6886 6886 = true := by decide +kernel
theorem part_giih : scan (.fork initial deck) 14 f_giih 4 7886 6887 = true := by decide +kernel
theorem part_giii : scan (.fork initial deck) 14 f_giii 4 8886 6888 = true := by decide +kernel
theorem part_giij : scan (.fork initial deck) 14 f_giij 4 9886 6889 = true := by decide +kernel
theorem part_giim : scan (.fork initial deck) 14 f_giim 4 12886 6892 = true := by decide +kernel
theorem part_giio : scan (.fork initial deck) 14 f_giio 4 14886 6894 = true := by decide +kernel
theorem part_gii : scan (.fork initial deck) 15 f_gii 3 886 688 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_giic
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_giig
  · apply takeCell
    · decide +kernel
    · exact part_giih
  · apply takeCell
    · decide +kernel
    · exact part_giii
  · apply takeCell
    · decide +kernel
    · exact part_giij
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_giim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_giio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gij : scan (.fork initial deck) 15 f_gij 3 986 689 = true := by decide +kernel
theorem part_gik : scan (.fork initial deck) 15 f_gik 3 1086 690 = true := by decide +kernel
theorem part_gil : scan (.fork initial deck) 15 f_gil 3 1186 691 = true := by decide +kernel
theorem part_gim : scan (.fork initial deck) 15 f_gim 3 1286 692 = true := by decide +kernel
theorem part_gir : scan (.fork initial deck) 15 f_gir 3 1786 697 = true := by decide +kernel
theorem part_gis : scan (.fork initial deck) 15 f_gis 3 1886 698 = true := by decide +kernel
theorem part_gi : scan (.fork initial deck) 16 f_gi 2 86 68 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gia
  · apply takeCell
    · decide +kernel
    · exact part_gib
  · apply takeCell
    · decide +kernel
    · exact part_gic
  · apply takeCell
    · decide +kernel
    · exact part_gid
  · apply takeCell
    · decide +kernel
    · exact part_gie
  · apply takeCell
    · decide +kernel
    · exact part_gif
  · apply takeCell
    · decide +kernel
    · exact part_gig
  · apply takeCell
    · decide +kernel
    · exact part_gih
  · apply takeCell
    · decide +kernel
    · exact part_gii
  · apply takeCell
    · decide +kernel
    · exact part_gij
  · apply takeCell
    · decide +kernel
    · exact part_gik
  · apply takeCell
    · decide +kernel
    · exact part_gil
  · apply takeCell
    · decide +kernel
    · exact part_gim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gir
  · apply takeCell
    · decide +kernel
    · exact part_gis

theorem part_gja : scan (.fork initial deck) 15 f_gja 3 96 690 = true := by decide +kernel
theorem part_gjbi : scan (.fork initial deck) 14 f_gjbi 4 8196 6918 = true := by decide +kernel
theorem part_gjbn : scan (.fork initial deck) 14 f_gjbn 4 13196 6923 = true := by decide +kernel
theorem part_gjbo : scan (.fork initial deck) 14 f_gjbo 4 14196 6924 = true := by decide +kernel
theorem part_gjbs : scan (.fork initial deck) 14 f_gjbs 4 18196 6928 = true := by decide +kernel
theorem part_gjb : scan (.fork initial deck) 15 f_gjb 3 196 691 = true := by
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
    · exact part_gjbi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjbn
  · apply takeCell
    · decide +kernel
    · exact part_gjbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjbs

theorem part_gjc : scan (.fork initial deck) 15 f_gjc 3 296 692 = true := by decide +kernel
theorem part_gjda : scan (.fork initial deck) 14 f_gjda 4 396 6930 = true := by decide +kernel
theorem part_gjdb : scan (.fork initial deck) 14 f_gjdb 4 1396 6931 = true := by decide +kernel
theorem part_gjdc : scan (.fork initial deck) 14 f_gjdc 4 2396 6932 = true := by decide +kernel
theorem part_gjdd : scan (.fork initial deck) 14 f_gjdd 4 3396 6933 = true := by decide +kernel
theorem part_gjde : scan (.fork initial deck) 14 f_gjde 4 4396 6934 = true := by decide +kernel
theorem part_gjdf : scan (.fork initial deck) 14 f_gjdf 4 5396 6935 = true := by decide +kernel
theorem part_gjdg : scan (.fork initial deck) 14 f_gjdg 4 6396 6936 = true := by decide +kernel
theorem part_gjdh : scan (.fork initial deck) 14 f_gjdh 4 7396 6937 = true := by decide +kernel
theorem part_gjdi : scan (.fork initial deck) 14 f_gjdi 4 8396 6938 = true := by decide +kernel
theorem part_gjdj : scan (.fork initial deck) 14 f_gjdj 4 9396 6939 = true := by decide +kernel
theorem part_gjd : scan (.fork initial deck) 15 f_gjd 3 396 693 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gjda
  · apply takeCell
    · decide +kernel
    · exact part_gjdb
  · apply takeCell
    · decide +kernel
    · exact part_gjdc
  · apply takeCell
    · decide +kernel
    · exact part_gjdd
  · apply takeCell
    · decide +kernel
    · exact part_gjde
  · apply takeCell
    · decide +kernel
    · exact part_gjdf
  · apply takeCell
    · decide +kernel
    · exact part_gjdg
  · apply takeCell
    · decide +kernel
    · exact part_gjdh
  · apply takeCell
    · decide +kernel
    · exact part_gjdi
  · apply takeCell
    · decide +kernel
    · exact part_gjdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gje : scan (.fork initial deck) 15 f_gje 3 496 694 = true := by decide +kernel
theorem part_gjfc : scan (.fork initial deck) 14 f_gjfc 4 2596 6952 = true := by decide +kernel
theorem part_gjfe : scan (.fork initial deck) 14 f_gjfe 4 4596 6954 = true := by decide +kernel
theorem part_gjff : scan (.fork initial deck) 14 f_gjff 4 5596 6955 = true := by decide +kernel
theorem part_gjfi : scan (.fork initial deck) 14 f_gjfi 4 8596 6958 = true := by decide +kernel
theorem part_gjfk : scan (.fork initial deck) 14 f_gjfk 4 10596 6960 = true := by decide +kernel
theorem part_gjf : scan (.fork initial deck) 15 f_gjf 3 596 695 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjfe
  · apply takeCell
    · decide +kernel
    · exact part_gjff
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjfi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gjg : scan (.fork initial deck) 15 f_gjg 3 696 696 = true := by decide +kernel
theorem part_gjhe : scan (.fork initial deck) 14 f_gjhe 4 4796 6974 = true := by decide +kernel
theorem part_gjhf : scan (.fork initial deck) 14 f_gjhf 4 5796 6975 = true := by decide +kernel
theorem part_gjhg : scan (.fork initial deck) 14 f_gjhg 4 6796 6976 = true := by decide +kernel
theorem part_gjhh : scan (.fork initial deck) 14 f_gjhh 4 7796 6977 = true := by decide +kernel
theorem part_gjhi : scan (.fork initial deck) 14 f_gjhi 4 8796 6978 = true := by decide +kernel
theorem part_gjhj : scan (.fork initial deck) 14 f_gjhj 4 9796 6979 = true := by decide +kernel
theorem part_gjhl : scan (.fork initial deck) 14 f_gjhl 4 11796 6981 = true := by decide +kernel
theorem part_gjh : scan (.fork initial deck) 15 f_gjh 3 796 697 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjhe
  · apply takeCell
    · decide +kernel
    · exact part_gjhf
  · apply takeCell
    · decide +kernel
    · exact part_gjhg
  · apply takeCell
    · decide +kernel
    · exact part_gjhh
  · apply takeCell
    · decide +kernel
    · exact part_gjhi
  · apply takeCell
    · decide +kernel
    · exact part_gjhj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjhl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gji : scan (.fork initial deck) 15 f_gji 3 896 698 = true := by decide +kernel
theorem part_gjja : scan (.fork initial deck) 14 f_gjja 4 996 6990 = true := by decide +kernel
theorem part_gjjb : scan (.fork initial deck) 14 f_gjjb 4 1996 6991 = true := by decide +kernel
theorem part_gjjg : scan (.fork initial deck) 14 f_gjjg 4 6996 6996 = true := by decide +kernel
theorem part_gjjh : scan (.fork initial deck) 14 f_gjjh 4 7996 6997 = true := by decide +kernel
theorem part_gjji : scan (.fork initial deck) 14 f_gjji 4 8996 6998 = true := by decide +kernel
theorem part_gjjj : scan (.fork initial deck) 14 f_gjjj 4 9996 6999 = true := by decide +kernel
theorem part_gjjo : scan (.fork initial deck) 14 f_gjjo 4 14996 7004 = true := by decide +kernel
theorem part_gjjq : scan (.fork initial deck) 14 f_gjjq 4 16996 7006 = true := by decide +kernel
theorem part_gjj : scan (.fork initial deck) 15 f_gjj 3 996 699 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gjja
  · apply takeCell
    · decide +kernel
    · exact part_gjjb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjjg
  · apply takeCell
    · decide +kernel
    · exact part_gjjh
  · apply takeCell
    · decide +kernel
    · exact part_gjji
  · apply takeCell
    · decide +kernel
    · exact part_gjjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjjo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjjq
  · decide +kernel
  · decide +kernel

theorem part_gjm : scan (.fork initial deck) 15 f_gjm 3 1296 702 = true := by decide +kernel
theorem part_gj : scan (.fork initial deck) 16 f_gj 2 96 69 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gja
  · apply takeCell
    · decide +kernel
    · exact part_gjb
  · apply takeCell
    · decide +kernel
    · exact part_gjc
  · apply takeCell
    · decide +kernel
    · exact part_gjd
  · apply takeCell
    · decide +kernel
    · exact part_gje
  · apply takeCell
    · decide +kernel
    · exact part_gjf
  · apply takeCell
    · decide +kernel
    · exact part_gjg
  · apply takeCell
    · decide +kernel
    · exact part_gjh
  · apply takeCell
    · decide +kernel
    · exact part_gji
  · apply takeCell
    · decide +kernel
    · exact part_gjj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gjm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gka : scan (.fork initial deck) 15 f_gka 3 106 700 = true := by decide +kernel
theorem part_gkda : scan (.fork initial deck) 14 f_gkda 4 406 7030 = true := by decide +kernel
theorem part_gkde : scan (.fork initial deck) 14 f_gkde 4 4406 7034 = true := by decide +kernel
theorem part_gkdf : scan (.fork initial deck) 14 f_gkdf 4 5406 7035 = true := by decide +kernel
theorem part_gkd : scan (.fork initial deck) 15 f_gkd 3 406 703 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gkda
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkde
  · apply takeCell
    · decide +kernel
    · exact part_gkdf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkea : scan (.fork initial deck) 14 f_gkea 4 506 7040 = true := by decide +kernel
theorem part_gkec : scan (.fork initial deck) 14 f_gkec 4 2506 7042 = true := by decide +kernel
theorem part_gkee : scan (.fork initial deck) 14 f_gkee 4 4506 7044 = true := by decide +kernel
theorem part_gkef : scan (.fork initial deck) 14 f_gkef 4 5506 7045 = true := by decide +kernel
theorem part_gkeg : scan (.fork initial deck) 14 f_gkeg 4 6506 7046 = true := by decide +kernel
theorem part_gkei : scan (.fork initial deck) 14 f_gkei 4 8506 7048 = true := by decide +kernel
theorem part_gkek : scan (.fork initial deck) 14 f_gkek 4 10506 7050 = true := by decide +kernel
theorem part_gken : scan (.fork initial deck) 14 f_gken 4 13506 7053 = true := by decide +kernel
theorem part_gke : scan (.fork initial deck) 15 f_gke 3 506 704 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gkea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkee
  · apply takeCell
    · decide +kernel
    · exact part_gkef
  · apply takeCell
    · decide +kernel
    · exact part_gkeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkek
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gken
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkfa : scan (.fork initial deck) 14 f_gkfa 4 606 7050 = true := by decide +kernel
theorem part_gkfb : scan (.fork initial deck) 14 f_gkfb 4 1606 7051 = true := by decide +kernel
theorem part_gkfc : scan (.fork initial deck) 14 f_gkfc 4 2606 7052 = true := by decide +kernel
theorem part_gkfd : scan (.fork initial deck) 14 f_gkfd 4 3606 7053 = true := by decide +kernel
theorem part_gkfe : scan (.fork initial deck) 14 f_gkfe 4 4606 7054 = true := by decide +kernel
theorem part_gkff : scan (.fork initial deck) 14 f_gkff 4 5606 7055 = true := by decide +kernel
theorem part_gkfg : scan (.fork initial deck) 14 f_gkfg 4 6606 7056 = true := by decide +kernel
theorem part_gkfh : scan (.fork initial deck) 14 f_gkfh 4 7606 7057 = true := by decide +kernel
theorem part_gkfi : scan (.fork initial deck) 14 f_gkfi 4 8606 7058 = true := by decide +kernel
theorem part_gkfj : scan (.fork initial deck) 14 f_gkfj 4 9606 7059 = true := by decide +kernel
theorem part_gkfl : scan (.fork initial deck) 14 f_gkfl 4 11606 7061 = true := by decide +kernel
theorem part_gkf : scan (.fork initial deck) 15 f_gkf 3 606 705 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gkfa
  · apply takeCell
    · decide +kernel
    · exact part_gkfb
  · apply takeCell
    · decide +kernel
    · exact part_gkfc
  · apply takeCell
    · decide +kernel
    · exact part_gkfd
  · apply takeCell
    · decide +kernel
    · exact part_gkfe
  · apply takeCell
    · decide +kernel
    · exact part_gkff
  · apply takeCell
    · decide +kernel
    · exact part_gkfg
  · apply takeCell
    · decide +kernel
    · exact part_gkfh
  · apply takeCell
    · decide +kernel
    · exact part_gkfi
  · apply takeCell
    · decide +kernel
    · exact part_gkfj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkgc : scan (.fork initial deck) 14 f_gkgc 4 2706 7062 = true := by decide +kernel
theorem part_gkge : scan (.fork initial deck) 14 f_gkge 4 4706 7064 = true := by decide +kernel
theorem part_gkgf : scan (.fork initial deck) 14 f_gkgf 4 5706 7065 = true := by decide +kernel
theorem part_gkgi : scan (.fork initial deck) 14 f_gkgi 4 8706 7068 = true := by decide +kernel
theorem part_gkgq : scan (.fork initial deck) 14 f_gkgq 4 16706 7076 = true := by decide +kernel
theorem part_gkg : scan (.fork initial deck) 15 f_gkg 3 706 706 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkgc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkge
  · apply takeCell
    · decide +kernel
    · exact part_gkgf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkgq
  · decide +kernel
  · decide +kernel

theorem part_gkhc : scan (.fork initial deck) 14 f_gkhc 4 2806 7072 = true := by decide +kernel
theorem part_gkhd : scan (.fork initial deck) 14 f_gkhd 4 3806 7073 = true := by decide +kernel
theorem part_gkhe : scan (.fork initial deck) 14 f_gkhe 4 4806 7074 = true := by decide +kernel
theorem part_gkhg : scan (.fork initial deck) 14 f_gkhg 4 6806 7076 = true := by decide +kernel
theorem part_gkhh : scan (.fork initial deck) 14 f_gkhh 4 7806 7077 = true := by decide +kernel
theorem part_gkhi : scan (.fork initial deck) 14 f_gkhi 4 8806 7078 = true := by decide +kernel
theorem part_gkhj : scan (.fork initial deck) 14 f_gkhj 4 9806 7079 = true := by decide +kernel
theorem part_gkhk : scan (.fork initial deck) 14 f_gkhk 4 10806 7080 = true := by decide +kernel
theorem part_gkhllh : scan (.fork initial deck) 12 f_gkhllh 6 821806 708217 = true := by decide +kernel
theorem part_gkhllj : scan (.fork initial deck) 12 f_gkhllj 6 1021806 708219 = true := by decide +kernel
theorem part_gkhll : scan (.fork initial deck) 13 f_gkhll 5 121806 70821 = true := by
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
    · exact part_gkhllh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkhllj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkhl : scan (.fork initial deck) 14 f_gkhl 4 11806 7081 = true := by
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
    · exact part_gkhll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkhm : scan (.fork initial deck) 14 f_gkhm 4 12806 7082 = true := by decide +kernel
theorem part_gkh : scan (.fork initial deck) 15 f_gkh 3 806 707 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkhc
  · apply takeCell
    · decide +kernel
    · exact part_gkhd
  · apply takeCell
    · decide +kernel
    · exact part_gkhe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkhg
  · apply takeCell
    · decide +kernel
    · exact part_gkhh
  · apply takeCell
    · decide +kernel
    · exact part_gkhi
  · apply takeCell
    · decide +kernel
    · exact part_gkhj
  · apply takeCell
    · decide +kernel
    · exact part_gkhk
  · apply takeCell
    · decide +kernel
    · exact part_gkhl
  · apply takeCell
    · decide +kernel
    · exact part_gkhm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkie : scan (.fork initial deck) 14 f_gkie 4 4906 7084 = true := by decide +kernel
theorem part_gkii : scan (.fork initial deck) 14 f_gkii 4 8906 7088 = true := by decide +kernel
theorem part_gkij : scan (.fork initial deck) 14 f_gkij 4 9906 7089 = true := by decide +kernel
theorem part_gkik : scan (.fork initial deck) 14 f_gkik 4 10906 7090 = true := by decide +kernel
theorem part_gkim : scan (.fork initial deck) 14 f_gkim 4 12906 7092 = true := by decide +kernel
theorem part_gkio : scan (.fork initial deck) 14 f_gkio 4 14906 7094 = true := by decide +kernel
theorem part_gkiq : scan (.fork initial deck) 14 f_gkiq 4 16906 7096 = true := by decide +kernel
theorem part_gki : scan (.fork initial deck) 15 f_gki 3 906 708 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkii
  · apply takeCell
    · decide +kernel
    · exact part_gkij
  · apply takeCell
    · decide +kernel
    · exact part_gkik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkiq
  · decide +kernel
  · decide +kernel

theorem part_gkje : scan (.fork initial deck) 14 f_gkje 4 5006 7094 = true := by decide +kernel
theorem part_gkjf : scan (.fork initial deck) 14 f_gkjf 4 6006 7095 = true := by decide +kernel
theorem part_gkjg : scan (.fork initial deck) 14 f_gkjg 4 7006 7096 = true := by decide +kernel
theorem part_gkjj : scan (.fork initial deck) 14 f_gkjj 4 10006 7099 = true := by decide +kernel
theorem part_gkjk : scan (.fork initial deck) 14 f_gkjk 4 11006 7100 = true := by decide +kernel
theorem part_gkj : scan (.fork initial deck) 15 f_gkj 3 1006 709 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkje
  · apply takeCell
    · decide +kernel
    · exact part_gkjf
  · apply takeCell
    · decide +kernel
    · exact part_gkjg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkjj
  · apply takeCell
    · decide +kernel
    · exact part_gkjk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkkf : scan (.fork initial deck) 14 f_gkkf 4 6106 7105 = true := by decide +kernel
theorem part_gkkg : scan (.fork initial deck) 14 f_gkkg 4 7106 7106 = true := by decide +kernel
theorem part_gkkh : scan (.fork initial deck) 14 f_gkkh 4 8106 7107 = true := by decide +kernel
theorem part_gkkk : scan (.fork initial deck) 14 f_gkkk 4 11106 7110 = true := by decide +kernel
theorem part_gkkl : scan (.fork initial deck) 14 f_gkkl 4 12106 7111 = true := by decide +kernel
theorem part_gkkm : scan (.fork initial deck) 14 f_gkkm 4 13106 7112 = true := by decide +kernel
theorem part_gkko : scan (.fork initial deck) 14 f_gkko 4 15106 7114 = true := by decide +kernel
theorem part_gkk : scan (.fork initial deck) 15 f_gkk 3 1106 710 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkkf
  · apply takeCell
    · decide +kernel
    · exact part_gkkg
  · apply takeCell
    · decide +kernel
    · exact part_gkkh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkkk
  · apply takeCell
    · decide +kernel
    · exact part_gkkl
  · apply takeCell
    · decide +kernel
    · exact part_gkkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gkla : scan (.fork initial deck) 14 f_gkla 4 1206 7110 = true := by decide +kernel
theorem part_gklc : scan (.fork initial deck) 14 f_gklc 4 3206 7112 = true := by decide +kernel
theorem part_gkld : scan (.fork initial deck) 14 f_gkld 4 4206 7113 = true := by decide +kernel
theorem part_gkle : scan (.fork initial deck) 14 f_gkle 4 5206 7114 = true := by decide +kernel
theorem part_gklf : scan (.fork initial deck) 14 f_gklf 4 6206 7115 = true := by decide +kernel
theorem part_gklg : scan (.fork initial deck) 14 f_gklg 4 7206 7116 = true := by decide +kernel
theorem part_gklj : scan (.fork initial deck) 14 f_gklj 4 10206 7119 = true := by decide +kernel
theorem part_gklk : scan (.fork initial deck) 14 f_gklk 4 11206 7120 = true := by decide +kernel
theorem part_gkll : scan (.fork initial deck) 14 f_gkll 4 12206 7121 = true := by decide +kernel
theorem part_gkln : scan (.fork initial deck) 14 f_gkln 4 14206 7123 = true := by decide +kernel
theorem part_gklo : scan (.fork initial deck) 14 f_gklo 4 15206 7124 = true := by decide +kernel
theorem part_gklp : scan (.fork initial deck) 14 f_gklp 4 16206 7125 = true := by decide +kernel
theorem part_gklq : scan (.fork initial deck) 14 f_gklq 4 17206 7126 = true := by decide +kernel
theorem part_gklr : scan (.fork initial deck) 14 f_gklr 4 18206 7127 = true := by decide +kernel
theorem part_gkl : scan (.fork initial deck) 15 f_gkl 3 1206 711 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gkla
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gklc
  · apply takeCell
    · decide +kernel
    · exact part_gkld
  · apply takeCell
    · decide +kernel
    · exact part_gkle
  · apply takeCell
    · decide +kernel
    · exact part_gklf
  · apply takeCell
    · decide +kernel
    · exact part_gklg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gklj
  · apply takeCell
    · decide +kernel
    · exact part_gklk
  · apply takeCell
    · decide +kernel
    · exact part_gkll
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkln
  · apply takeCell
    · decide +kernel
    · exact part_gklo
  · apply takeCell
    · decide +kernel
    · exact part_gklp
  · apply takeCell
    · decide +kernel
    · exact part_gklq
  · apply takeCell
    · decide +kernel
    · exact part_gklr
  · decide +kernel

theorem part_gkmh : scan (.fork initial deck) 14 f_gkmh 4 8306 7127 = true := by decide +kernel
theorem part_gkmk : scan (.fork initial deck) 14 f_gkmk 4 11306 7130 = true := by decide +kernel
theorem part_gkmo : scan (.fork initial deck) 14 f_gkmo 4 15306 7134 = true := by decide +kernel
theorem part_gkmq : scan (.fork initial deck) 14 f_gkmq 4 17306 7136 = true := by decide +kernel
theorem part_gkm : scan (.fork initial deck) 15 f_gkm 3 1306 712 = true := by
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
    · exact part_gkmh
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkmq
  · decide +kernel
  · decide +kernel

theorem part_gknh : scan (.fork initial deck) 14 f_gknh 4 8406 7137 = true := by decide +kernel
theorem part_gknj : scan (.fork initial deck) 14 f_gknj 4 10406 7139 = true := by decide +kernel
theorem part_gknk : scan (.fork initial deck) 14 f_gknk 4 11406 7140 = true := by decide +kernel
theorem part_gkno : scan (.fork initial deck) 14 f_gkno 4 15406 7144 = true := by decide +kernel
theorem part_gkn : scan (.fork initial deck) 15 f_gkn 3 1406 713 = true := by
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
    · exact part_gknh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gknj
  · apply takeCell
    · decide +kernel
    · exact part_gknk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkno
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gko : scan (.fork initial deck) 15 f_gko 3 1506 714 = true := by decide +kernel
theorem part_gkp : scan (.fork initial deck) 15 f_gkp 3 1606 715 = true := by decide +kernel
theorem part_gkq : scan (.fork initial deck) 15 f_gkq 3 1706 716 = true := by decide +kernel
theorem part_gkra : scan (.fork initial deck) 14 f_gkra 4 1806 7170 = true := by decide +kernel
theorem part_gkrb : scan (.fork initial deck) 14 f_gkrb 4 2806 7171 = true := by decide +kernel
theorem part_gkre : scan (.fork initial deck) 14 f_gkre 4 5806 7174 = true := by decide +kernel
theorem part_gkrf : scan (.fork initial deck) 14 f_gkrf 4 6806 7175 = true := by decide +kernel
theorem part_gkrj : scan (.fork initial deck) 14 f_gkrj 4 10806 7179 = true := by decide +kernel
theorem part_gkr : scan (.fork initial deck) 15 f_gkr 3 1806 717 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gkra
  · apply takeCell
    · decide +kernel
    · exact part_gkrb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkre
  · apply takeCell
    · decide +kernel
    · exact part_gkrf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gks : scan (.fork initial deck) 15 f_gks 3 1906 718 = true := by decide +kernel
theorem part_gk : scan (.fork initial deck) 16 f_gk 2 106 70 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gka
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gkd
  · apply takeCell
    · decide +kernel
    · exact part_gke
  · apply takeCell
    · decide +kernel
    · exact part_gkf
  · apply takeCell
    · decide +kernel
    · exact part_gkg
  · apply takeCell
    · decide +kernel
    · exact part_gkh
  · apply takeCell
    · decide +kernel
    · exact part_gki
  · apply takeCell
    · decide +kernel
    · exact part_gkj
  · apply takeCell
    · decide +kernel
    · exact part_gkk
  · apply takeCell
    · decide +kernel
    · exact part_gkl
  · apply takeCell
    · decide +kernel
    · exact part_gkm
  · apply takeCell
    · decide +kernel
    · exact part_gkn
  · apply takeCell
    · decide +kernel
    · exact part_gko
  · apply takeCell
    · decide +kernel
    · exact part_gkp
  · apply takeCell
    · decide +kernel
    · exact part_gkq
  · apply takeCell
    · decide +kernel
    · exact part_gkr
  · apply takeCell
    · decide +kernel
    · exact part_gks

theorem part_glb : scan (.fork initial deck) 15 f_glb 3 216 711 = true := by decide +kernel
theorem part_glg : scan (.fork initial deck) 15 f_glg 3 716 716 = true := by decide +kernel
theorem part_glh : scan (.fork initial deck) 15 f_glh 3 816 717 = true := by decide +kernel
theorem part_gli : scan (.fork initial deck) 15 f_gli 3 916 718 = true := by decide +kernel
theorem part_glj : scan (.fork initial deck) 15 f_glj 3 1016 719 = true := by decide +kernel
theorem part_gll : scan (.fork initial deck) 15 f_gll 3 1216 721 = true := by decide +kernel
theorem part_glp : scan (.fork initial deck) 15 f_glp 3 1616 725 = true := by decide +kernel
theorem part_gl : scan (.fork initial deck) 16 f_gl 2 116 71 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_glb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_glg
  · apply takeCell
    · decide +kernel
    · exact part_glh
  · apply takeCell
    · decide +kernel
    · exact part_gli
  · apply takeCell
    · decide +kernel
    · exact part_glj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_glp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gmg : scan (.fork initial deck) 15 f_gmg 3 726 726 = true := by decide +kernel
theorem part_gmi : scan (.fork initial deck) 15 f_gmi 3 926 728 = true := by decide +kernel
theorem part_gmj : scan (.fork initial deck) 15 f_gmj 3 1026 729 = true := by decide +kernel
theorem part_gmke : scan (.fork initial deck) 14 f_gmke 4 5126 7304 = true := by decide +kernel
theorem part_gmki : scan (.fork initial deck) 14 f_gmki 4 9126 7308 = true := by decide +kernel
theorem part_gmkk : scan (.fork initial deck) 14 f_gmkk 4 11126 7310 = true := by decide +kernel
theorem part_gmkl : scan (.fork initial deck) 14 f_gmkl 4 12126 7311 = true := by decide +kernel
theorem part_gmkmk : scan (.fork initial deck) 13 f_gmkmk 5 113126 73130 = true := by decide +kernel
theorem part_gmkmo : scan (.fork initial deck) 13 f_gmkmo 5 153126 73134 = true := by decide +kernel
theorem part_gmkmq : scan (.fork initial deck) 13 f_gmkmq 5 173126 73136 = true := by decide +kernel
theorem part_gmkm : scan (.fork initial deck) 14 f_gmkm 4 13126 7312 = true := by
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
    · exact part_gmkmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmkmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmkmq
  · decide +kernel
  · decide +kernel

theorem part_gmkn : scan (.fork initial deck) 14 f_gmkn 4 14126 7313 = true := by decide +kernel
theorem part_gmko : scan (.fork initial deck) 14 f_gmko 4 15126 7314 = true := by decide +kernel
theorem part_gmk : scan (.fork initial deck) 15 f_gmk 3 1126 730 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmkk
  · apply takeCell
    · decide +kernel
    · exact part_gmkl
  · apply takeCell
    · decide +kernel
    · exact part_gmkm
  · apply takeCell
    · decide +kernel
    · exact part_gmkn
  · apply takeCell
    · decide +kernel
    · exact part_gmko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gml : scan (.fork initial deck) 15 f_gml 3 1226 731 = true := by decide +kernel
theorem part_gmmg : scan (.fork initial deck) 14 f_gmmg 4 7326 7326 = true := by decide +kernel
theorem part_gmmi : scan (.fork initial deck) 14 f_gmmi 4 9326 7328 = true := by decide +kernel
theorem part_gmml : scan (.fork initial deck) 14 f_gmml 4 12326 7331 = true := by decide +kernel
theorem part_gmmm : scan (.fork initial deck) 14 f_gmmm 4 13326 7332 = true := by decide +kernel
theorem part_gmmn : scan (.fork initial deck) 14 f_gmmn 4 14326 7333 = true := by decide +kernel
theorem part_gmmp : scan (.fork initial deck) 14 f_gmmp 4 16326 7335 = true := by decide +kernel
theorem part_gmmq : scan (.fork initial deck) 14 f_gmmq 4 17326 7336 = true := by decide +kernel
theorem part_gmmr : scan (.fork initial deck) 14 f_gmmr 4 18326 7337 = true := by decide +kernel
theorem part_gmm : scan (.fork initial deck) 15 f_gmm 3 1326 732 = true := by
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
    · exact part_gmmg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmmi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmml
  · apply takeCell
    · decide +kernel
    · exact part_gmmm
  · apply takeCell
    · decide +kernel
    · exact part_gmmn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmmp
  · apply takeCell
    · decide +kernel
    · exact part_gmmq
  · apply takeCell
    · decide +kernel
    · exact part_gmmr
  · decide +kernel

theorem part_gmn : scan (.fork initial deck) 15 f_gmn 3 1426 733 = true := by decide +kernel
theorem part_gmoh : scan (.fork initial deck) 14 f_gmoh 4 8526 7347 = true := by decide +kernel
theorem part_gmoi : scan (.fork initial deck) 14 f_gmoi 4 9526 7348 = true := by decide +kernel
theorem part_gmoo : scan (.fork initial deck) 14 f_gmoo 4 15526 7354 = true := by decide +kernel
theorem part_gmoq : scan (.fork initial deck) 14 f_gmoq 4 17526 7356 = true := by decide +kernel
theorem part_gmo : scan (.fork initial deck) 15 f_gmo 3 1526 734 = true := by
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
    · exact part_gmoh
  · apply takeCell
    · decide +kernel
    · exact part_gmoi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmoq
  · decide +kernel
  · decide +kernel

theorem part_gmp : scan (.fork initial deck) 15 f_gmp 3 1626 735 = true := by decide +kernel
theorem part_gmq : scan (.fork initial deck) 15 f_gmq 3 1726 736 = true := by decide +kernel
theorem part_gmr : scan (.fork initial deck) 15 f_gmr 3 1826 737 = true := by decide +kernel
theorem part_gmsm : scan (.fork initial deck) 14 f_gmsm 4 13926 7392 = true := by decide +kernel
theorem part_gmso : scan (.fork initial deck) 14 f_gmso 4 15926 7394 = true := by decide +kernel
theorem part_gmsq : scan (.fork initial deck) 14 f_gmsq 4 17926 7396 = true := by decide +kernel
theorem part_gmss : scan (.fork initial deck) 14 f_gmss 4 19926 7398 = true := by decide +kernel
theorem part_gms : scan (.fork initial deck) 15 f_gms 3 1926 738 = true := by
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
    · exact part_gmsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmsq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmss

theorem part_gm : scan (.fork initial deck) 16 f_gm 2 126 72 = true := by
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
    · exact part_gmg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gmi
  · apply takeCell
    · decide +kernel
    · exact part_gmj
  · apply takeCell
    · decide +kernel
    · exact part_gmk
  · apply takeCell
    · decide +kernel
    · exact part_gml
  · apply takeCell
    · decide +kernel
    · exact part_gmm
  · apply takeCell
    · decide +kernel
    · exact part_gmn
  · apply takeCell
    · decide +kernel
    · exact part_gmo
  · apply takeCell
    · decide +kernel
    · exact part_gmp
  · apply takeCell
    · decide +kernel
    · exact part_gmq
  · apply takeCell
    · decide +kernel
    · exact part_gmr
  · apply takeCell
    · decide +kernel
    · exact part_gms

theorem part_gna : scan (.fork initial deck) 15 f_gna 3 136 730 = true := by decide +kernel
theorem part_gnba : scan (.fork initial deck) 14 f_gnba 4 236 7310 = true := by decide +kernel
theorem part_gnbb : scan (.fork initial deck) 14 f_gnbb 4 1236 7311 = true := by decide +kernel
theorem part_gnbj : scan (.fork initial deck) 14 f_gnbj 4 9236 7319 = true := by decide +kernel
theorem part_gnbk : scan (.fork initial deck) 14 f_gnbk 4 10236 7320 = true := by decide +kernel
theorem part_gnbm : scan (.fork initial deck) 14 f_gnbm 4 12236 7322 = true := by decide +kernel
theorem part_gnbo : scan (.fork initial deck) 14 f_gnbo 4 14236 7324 = true := by decide +kernel
theorem part_gnbp : scan (.fork initial deck) 14 f_gnbp 4 15236 7325 = true := by decide +kernel
theorem part_gnb : scan (.fork initial deck) 15 f_gnb 3 236 731 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gnba
  · apply takeCell
    · decide +kernel
    · exact part_gnbb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnbj
  · apply takeCell
    · decide +kernel
    · exact part_gnbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnbm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnbo
  · apply takeCell
    · decide +kernel
    · exact part_gnbp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnc : scan (.fork initial deck) 15 f_gnc 3 336 732 = true := by decide +kernel
theorem part_gndf : scan (.fork initial deck) 14 f_gndf 4 5436 7335 = true := by decide +kernel
theorem part_gndl : scan (.fork initial deck) 14 f_gndl 4 11436 7341 = true := by decide +kernel
theorem part_gndm : scan (.fork initial deck) 14 f_gndm 4 12436 7342 = true := by decide +kernel
theorem part_gndn : scan (.fork initial deck) 14 f_gndn 4 13436 7343 = true := by decide +kernel
theorem part_gndo : scan (.fork initial deck) 14 f_gndo 4 14436 7344 = true := by decide +kernel
theorem part_gnd : scan (.fork initial deck) 15 f_gnd 3 436 733 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gndf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gndl
  · apply takeCell
    · decide +kernel
    · exact part_gndm
  · apply takeCell
    · decide +kernel
    · exact part_gndn
  · apply takeCell
    · decide +kernel
    · exact part_gndo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnf : scan (.fork initial deck) 15 f_gnf 3 636 735 = true := by decide +kernel
theorem part_gnha : scan (.fork initial deck) 14 f_gnha 4 836 7370 = true := by decide +kernel
theorem part_gnhd : scan (.fork initial deck) 14 f_gnhd 4 3836 7373 = true := by decide +kernel
theorem part_gnhe : scan (.fork initial deck) 14 f_gnhe 4 4836 7374 = true := by decide +kernel
theorem part_gnh : scan (.fork initial deck) 15 f_gnh 3 836 737 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gnha
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnhd
  · apply takeCell
    · decide +kernel
    · exact part_gnhe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnic : scan (.fork initial deck) 14 f_gnic 4 2936 7382 = true := by decide +kernel
theorem part_gnid : scan (.fork initial deck) 14 f_gnid 4 3936 7383 = true := by decide +kernel
theorem part_gnij : scan (.fork initial deck) 14 f_gnij 4 9936 7389 = true := by decide +kernel
theorem part_gnik : scan (.fork initial deck) 14 f_gnik 4 10936 7390 = true := by decide +kernel
theorem part_gnil : scan (.fork initial deck) 14 f_gnil 4 11936 7391 = true := by decide +kernel
theorem part_gni : scan (.fork initial deck) 15 f_gni 3 936 738 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnic
  · apply takeCell
    · decide +kernel
    · exact part_gnid
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnij
  · apply takeCell
    · decide +kernel
    · exact part_gnik
  · apply takeCell
    · decide +kernel
    · exact part_gnil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnja : scan (.fork initial deck) 14 f_gnja 4 1036 7390 = true := by decide +kernel
theorem part_gnjcd : scan (.fork initial deck) 13 f_gnjcd 5 33036 73923 = true := by decide +kernel
theorem part_gnjce : scan (.fork initial deck) 13 f_gnjce 5 43036 73924 = true := by decide +kernel
theorem part_gnjc : scan (.fork initial deck) 14 f_gnjc 4 3036 7392 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjcd
  · apply takeCell
    · decide +kernel
    · exact part_gnjce
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnjde : scan (.fork initial deck) 13 f_gnjde 5 44036 73934 = true := by decide +kernel
theorem part_gnjdg : scan (.fork initial deck) 13 f_gnjdg 5 64036 73936 = true := by decide +kernel
theorem part_gnjdh : scan (.fork initial deck) 13 f_gnjdh 5 74036 73937 = true := by decide +kernel
theorem part_gnjdi : scan (.fork initial deck) 13 f_gnjdi 5 84036 73938 = true := by decide +kernel
theorem part_gnjd : scan (.fork initial deck) 14 f_gnjd 4 4036 7393 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjde
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjdg
  · apply takeCell
    · decide +kernel
    · exact part_gnjdh
  · apply takeCell
    · decide +kernel
    · exact part_gnjdi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnje : scan (.fork initial deck) 14 f_gnje 4 5036 7394 = true := by decide +kernel
theorem part_gnjf : scan (.fork initial deck) 14 f_gnjf 4 6036 7395 = true := by decide +kernel
theorem part_gnjh : scan (.fork initial deck) 14 f_gnjh 4 8036 7397 = true := by decide +kernel
theorem part_gnjj : scan (.fork initial deck) 14 f_gnjj 4 10036 7399 = true := by decide +kernel
theorem part_gnjl : scan (.fork initial deck) 14 f_gnjl 4 12036 7401 = true := by decide +kernel
theorem part_gnj : scan (.fork initial deck) 15 f_gnj 3 1036 739 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gnja
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjc
  · apply takeCell
    · decide +kernel
    · exact part_gnjd
  · apply takeCell
    · decide +kernel
    · exact part_gnje
  · apply takeCell
    · decide +kernel
    · exact part_gnjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gnk : scan (.fork initial deck) 15 f_gnk 3 1136 740 = true := by decide +kernel
theorem part_gnl : scan (.fork initial deck) 15 f_gnl 3 1236 741 = true := by decide +kernel
theorem part_gnm : scan (.fork initial deck) 15 f_gnm 3 1336 742 = true := by decide +kernel
theorem part_gnn : scan (.fork initial deck) 15 f_gnn 3 1436 743 = true := by decide +kernel
theorem part_gnp : scan (.fork initial deck) 15 f_gnp 3 1636 745 = true := by decide +kernel
theorem part_gnr : scan (.fork initial deck) 15 f_gnr 3 1836 747 = true := by decide +kernel
theorem part_gn : scan (.fork initial deck) 16 f_gn 2 136 73 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gna
  · apply takeCell
    · decide +kernel
    · exact part_gnb
  · apply takeCell
    · decide +kernel
    · exact part_gnc
  · apply takeCell
    · decide +kernel
    · exact part_gnd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnh
  · apply takeCell
    · decide +kernel
    · exact part_gni
  · apply takeCell
    · decide +kernel
    · exact part_gnj
  · apply takeCell
    · decide +kernel
    · exact part_gnk
  · apply takeCell
    · decide +kernel
    · exact part_gnl
  · apply takeCell
    · decide +kernel
    · exact part_gnm
  · apply takeCell
    · decide +kernel
    · exact part_gnn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gnr
  · decide +kernel

theorem part_goa : scan (.fork initial deck) 15 f_goa 3 146 740 = true := by decide +kernel
theorem part_goh : scan (.fork initial deck) 15 f_goh 3 846 747 = true := by decide +kernel
theorem part_goi : scan (.fork initial deck) 15 f_goi 3 946 748 = true := by decide +kernel
theorem part_gok : scan (.fork initial deck) 15 f_gok 3 1146 750 = true := by decide +kernel
theorem part_gom : scan (.fork initial deck) 15 f_gom 3 1346 752 = true := by decide +kernel
theorem part_gon : scan (.fork initial deck) 15 f_gon 3 1446 753 = true := by decide +kernel
theorem part_goof : scan (.fork initial deck) 14 f_goof 4 6546 7545 = true := by decide +kernel
theorem part_goog : scan (.fork initial deck) 14 f_goog 4 7546 7546 = true := by decide +kernel
theorem part_gooh : scan (.fork initial deck) 14 f_gooh 4 8546 7547 = true := by decide +kernel
theorem part_gooi : scan (.fork initial deck) 14 f_gooi 4 9546 7548 = true := by decide +kernel
theorem part_gooj : scan (.fork initial deck) 14 f_gooj 4 10546 7549 = true := by decide +kernel
theorem part_gook : scan (.fork initial deck) 14 f_gook 4 11546 7550 = true := by decide +kernel
theorem part_gool : scan (.fork initial deck) 14 f_gool 4 12546 7551 = true := by decide +kernel
theorem part_goom : scan (.fork initial deck) 14 f_goom 4 13546 7552 = true := by decide +kernel
theorem part_goon : scan (.fork initial deck) 14 f_goon 4 14546 7553 = true := by decide +kernel
theorem part_gooo : scan (.fork initial deck) 14 f_gooo 4 15546 7554 = true := by decide +kernel
theorem part_goo : scan (.fork initial deck) 15 f_goo 3 1546 754 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goof
  · apply takeCell
    · decide +kernel
    · exact part_goog
  · apply takeCell
    · decide +kernel
    · exact part_gooh
  · apply takeCell
    · decide +kernel
    · exact part_gooi
  · apply takeCell
    · decide +kernel
    · exact part_gooj
  · apply takeCell
    · decide +kernel
    · exact part_gook
  · apply takeCell
    · decide +kernel
    · exact part_gool
  · apply takeCell
    · decide +kernel
    · exact part_goom
  · apply takeCell
    · decide +kernel
    · exact part_goon
  · apply takeCell
    · decide +kernel
    · exact part_gooo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gop : scan (.fork initial deck) 15 f_gop 3 1646 755 = true := by decide +kernel
theorem part_goqh : scan (.fork initial deck) 14 f_goqh 4 8746 7567 = true := by decide +kernel
theorem part_goqi : scan (.fork initial deck) 14 f_goqi 4 9746 7568 = true := by decide +kernel
theorem part_goqj : scan (.fork initial deck) 14 f_goqj 4 10746 7569 = true := by decide +kernel
theorem part_goqk : scan (.fork initial deck) 14 f_goqk 4 11746 7570 = true := by decide +kernel
theorem part_goql : scan (.fork initial deck) 14 f_goql 4 12746 7571 = true := by decide +kernel
theorem part_goqm : scan (.fork initial deck) 14 f_goqm 4 13746 7572 = true := by decide +kernel
theorem part_goqo : scan (.fork initial deck) 14 f_goqo 4 15746 7574 = true := by decide +kernel
theorem part_goqp : scan (.fork initial deck) 14 f_goqp 4 16746 7575 = true := by decide +kernel
theorem part_goqq : scan (.fork initial deck) 14 f_goqq 4 17746 7576 = true := by decide +kernel
theorem part_goqs : scan (.fork initial deck) 14 f_goqs 4 19746 7578 = true := by decide +kernel
theorem part_goq : scan (.fork initial deck) 15 f_goq 3 1746 756 = true := by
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
    · exact part_goqh
  · apply takeCell
    · decide +kernel
    · exact part_goqi
  · apply takeCell
    · decide +kernel
    · exact part_goqj
  · apply takeCell
    · decide +kernel
    · exact part_goqk
  · apply takeCell
    · decide +kernel
    · exact part_goql
  · apply takeCell
    · decide +kernel
    · exact part_goqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goqo
  · apply takeCell
    · decide +kernel
    · exact part_goqp
  · apply takeCell
    · decide +kernel
    · exact part_goqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goqs

theorem part_gork : scan (.fork initial deck) 14 f_gork 4 11846 7580 = true := by decide +kernel
theorem part_goro : scan (.fork initial deck) 14 f_goro 4 15846 7584 = true := by decide +kernel
theorem part_gorr : scan (.fork initial deck) 14 f_gorr 4 18846 7587 = true := by decide +kernel
theorem part_gors : scan (.fork initial deck) 14 f_gors 4 19846 7588 = true := by decide +kernel
theorem part_gor : scan (.fork initial deck) 15 f_gor 3 1846 757 = true := by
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
    · exact part_gork
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goro
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gorr
  · apply takeCell
    · decide +kernel
    · exact part_gors

theorem part_gosa : scan (.fork initial deck) 14 f_gosa 4 1946 7580 = true := by decide +kernel
theorem part_gosd : scan (.fork initial deck) 14 f_gosd 4 4946 7583 = true := by decide +kernel
theorem part_gose : scan (.fork initial deck) 14 f_gose 4 5946 7584 = true := by decide +kernel
theorem part_gosi : scan (.fork initial deck) 14 f_gosi 4 9946 7588 = true := by decide +kernel
theorem part_gosj : scan (.fork initial deck) 14 f_gosj 4 10946 7589 = true := by decide +kernel
theorem part_gosk : scan (.fork initial deck) 14 f_gosk 4 11946 7590 = true := by decide +kernel
theorem part_goso : scan (.fork initial deck) 14 f_goso 4 15946 7594 = true := by decide +kernel
theorem part_gosq : scan (.fork initial deck) 14 f_gosq 4 17946 7596 = true := by decide +kernel
theorem part_goss : scan (.fork initial deck) 14 f_goss 4 19946 7598 = true := by decide +kernel
theorem part_gos : scan (.fork initial deck) 15 f_gos 3 1946 758 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gosa
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gosd
  · apply takeCell
    · decide +kernel
    · exact part_gose
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gosi
  · apply takeCell
    · decide +kernel
    · exact part_gosj
  · apply takeCell
    · decide +kernel
    · exact part_gosk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gosq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goss

theorem part_go : scan (.fork initial deck) 16 f_go 2 146 74 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_goa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_goh
  · apply takeCell
    · decide +kernel
    · exact part_goi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gom
  · apply takeCell
    · decide +kernel
    · exact part_gon
  · apply takeCell
    · decide +kernel
    · exact part_goo
  · apply takeCell
    · decide +kernel
    · exact part_gop
  · apply takeCell
    · decide +kernel
    · exact part_goq
  · apply takeCell
    · decide +kernel
    · exact part_gor
  · apply takeCell
    · decide +kernel
    · exact part_gos

theorem part_gpa : scan (.fork initial deck) 15 f_gpa 3 156 750 = true := by decide +kernel
theorem part_gpb : scan (.fork initial deck) 15 f_gpb 3 256 751 = true := by decide +kernel
theorem part_gpc : scan (.fork initial deck) 15 f_gpc 3 356 752 = true := by decide +kernel
theorem part_gpd : scan (.fork initial deck) 15 f_gpd 3 456 753 = true := by decide +kernel
theorem part_gpe : scan (.fork initial deck) 15 f_gpe 3 556 754 = true := by decide +kernel
theorem part_gpf : scan (.fork initial deck) 15 f_gpf 3 656 755 = true := by decide +kernel
theorem part_gpj : scan (.fork initial deck) 15 f_gpj 3 1056 759 = true := by decide +kernel
theorem part_gp : scan (.fork initial deck) 16 f_gp 2 156 75 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gpa
  · apply takeCell
    · decide +kernel
    · exact part_gpb
  · apply takeCell
    · decide +kernel
    · exact part_gpc
  · apply takeCell
    · decide +kernel
    · exact part_gpd
  · apply takeCell
    · decide +kernel
    · exact part_gpe
  · apply takeCell
    · decide +kernel
    · exact part_gpf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gpj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gqmk : scan (.fork initial deck) 14 f_gqmk 4 11366 7730 = true := by decide +kernel
theorem part_gqmq : scan (.fork initial deck) 14 f_gqmq 4 17366 7736 = true := by decide +kernel
theorem part_gqm : scan (.fork initial deck) 15 f_gqm 3 1366 772 = true := by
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
    · exact part_gqmk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gqmq
  · decide +kernel
  · decide +kernel

theorem part_gqo : scan (.fork initial deck) 15 f_gqo 3 1566 774 = true := by decide +kernel
theorem part_gqp : scan (.fork initial deck) 15 f_gqp 3 1666 775 = true := by decide +kernel
theorem part_gqq : scan (.fork initial deck) 15 f_gqq 3 1766 776 = true := by decide +kernel
theorem part_gq : scan (.fork initial deck) 16 f_gq 2 166 76 = true := by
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
    · exact part_gqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gqo
  · apply takeCell
    · decide +kernel
    · exact part_gqp
  · apply takeCell
    · decide +kernel
    · exact part_gqq
  · decide +kernel
  · decide +kernel

theorem part_grc : scan (.fork initial deck) 15 f_grc 3 376 772 = true := by decide +kernel
theorem part_grd : scan (.fork initial deck) 15 f_grd 3 476 773 = true := by decide +kernel
theorem part_grf : scan (.fork initial deck) 15 f_grf 3 676 775 = true := by decide +kernel
theorem part_grg : scan (.fork initial deck) 15 f_grg 3 776 776 = true := by decide +kernel
theorem part_grh : scan (.fork initial deck) 15 f_grh 3 876 777 = true := by decide +kernel
theorem part_grj : scan (.fork initial deck) 15 f_grj 3 1076 779 = true := by decide +kernel
theorem part_gr : scan (.fork initial deck) 16 f_gr 2 176 77 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_grc
  · apply takeCell
    · decide +kernel
    · exact part_grd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_grf
  · apply takeCell
    · decide +kernel
    · exact part_grg
  · apply takeCell
    · decide +kernel
    · exact part_grh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_grj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gsaj : scan (.fork initial deck) 14 f_gsaj 4 9186 7809 = true := by decide +kernel
theorem part_gsak : scan (.fork initial deck) 14 f_gsak 4 10186 7810 = true := by decide +kernel
theorem part_gsao : scan (.fork initial deck) 14 f_gsao 4 14186 7814 = true := by decide +kernel
theorem part_gsaq : scan (.fork initial deck) 14 f_gsaq 4 16186 7816 = true := by decide +kernel
theorem part_gsas : scan (.fork initial deck) 14 f_gsas 4 18186 7818 = true := by decide +kernel
theorem part_gsa : scan (.fork initial deck) 15 f_gsa 3 186 780 = true := by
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
    · exact part_gsaj
  · apply takeCell
    · decide +kernel
    · exact part_gsak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsaq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsas

theorem part_gsbd : scan (.fork initial deck) 14 f_gsbd 4 3286 7813 = true := by decide +kernel
theorem part_gsbe : scan (.fork initial deck) 14 f_gsbe 4 4286 7814 = true := by decide +kernel
theorem part_gsbi : scan (.fork initial deck) 14 f_gsbi 4 8286 7818 = true := by decide +kernel
theorem part_gsbj : scan (.fork initial deck) 14 f_gsbj 4 9286 7819 = true := by decide +kernel
theorem part_gsbl : scan (.fork initial deck) 14 f_gsbl 4 11286 7821 = true := by decide +kernel
theorem part_gsbm : scan (.fork initial deck) 14 f_gsbm 4 12286 7822 = true := by decide +kernel
theorem part_gsbp : scan (.fork initial deck) 14 f_gsbp 4 15286 7825 = true := by decide +kernel
theorem part_gsbq : scan (.fork initial deck) 14 f_gsbq 4 16286 7826 = true := by decide +kernel
theorem part_gsb : scan (.fork initial deck) 15 f_gsb 3 286 781 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsbd
  · apply takeCell
    · decide +kernel
    · exact part_gsbe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsbi
  · apply takeCell
    · decide +kernel
    · exact part_gsbj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsbl
  · apply takeCell
    · decide +kernel
    · exact part_gsbm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsbp
  · apply takeCell
    · decide +kernel
    · exact part_gsbq
  · decide +kernel
  · decide +kernel

theorem part_gsc : scan (.fork initial deck) 15 f_gsc 3 386 782 = true := by decide +kernel
theorem part_gse : scan (.fork initial deck) 15 f_gse 3 586 784 = true := by decide +kernel
theorem part_gsfd : scan (.fork initial deck) 14 f_gsfd 4 3686 7853 = true := by decide +kernel
theorem part_gsfe : scan (.fork initial deck) 14 f_gsfe 4 4686 7854 = true := by decide +kernel
theorem part_gsfi : scan (.fork initial deck) 14 f_gsfi 4 8686 7858 = true := by decide +kernel
theorem part_gsfj : scan (.fork initial deck) 14 f_gsfj 4 9686 7859 = true := by decide +kernel
theorem part_gsf : scan (.fork initial deck) 15 f_gsf 3 686 785 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsfd
  · apply takeCell
    · decide +kernel
    · exact part_gsfe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsfi
  · apply takeCell
    · decide +kernel
    · exact part_gsfj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gsga : scan (.fork initial deck) 14 f_gsga 4 786 7860 = true := by decide +kernel
theorem part_gsgb : scan (.fork initial deck) 14 f_gsgb 4 1786 7861 = true := by decide +kernel
theorem part_gsge : scan (.fork initial deck) 14 f_gsge 4 4786 7864 = true := by decide +kernel
theorem part_gsgi : scan (.fork initial deck) 14 f_gsgi 4 8786 7868 = true := by decide +kernel
theorem part_gsgm : scan (.fork initial deck) 14 f_gsgm 4 12786 7872 = true := by decide +kernel
theorem part_gsg : scan (.fork initial deck) 15 f_gsg 3 786 786 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gsga
  · apply takeCell
    · decide +kernel
    · exact part_gsgb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsge
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsgi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_gsj : scan (.fork initial deck) 15 f_gsj 3 1086 789 = true := by decide +kernel
theorem part_gske : scan (.fork initial deck) 14 f_gske 4 5186 7904 = true := by decide +kernel
theorem part_gski : scan (.fork initial deck) 14 f_gski 4 9186 7908 = true := by decide +kernel
theorem part_gskm : scan (.fork initial deck) 14 f_gskm 4 13186 7912 = true := by decide +kernel
theorem part_gsks : scan (.fork initial deck) 14 f_gsks 4 19186 7918 = true := by decide +kernel
theorem part_gsk : scan (.fork initial deck) 15 f_gsk 3 1186 790 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gske
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gski
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gskm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsks

theorem part_gsl : scan (.fork initial deck) 15 f_gsl 3 1286 791 = true := by decide +kernel
theorem part_gsm : scan (.fork initial deck) 15 f_gsm 3 1386 792 = true := by decide +kernel
theorem part_gsn : scan (.fork initial deck) 15 f_gsn 3 1486 793 = true := by decide +kernel
theorem part_gsoa : scan (.fork initial deck) 14 f_gsoa 4 1586 7940 = true := by decide +kernel
theorem part_gsoc : scan (.fork initial deck) 14 f_gsoc 4 3586 7942 = true := by decide +kernel
theorem part_gsoe : scan (.fork initial deck) 14 f_gsoe 4 5586 7944 = true := by decide +kernel
theorem part_gsog : scan (.fork initial deck) 14 f_gsog 4 7586 7946 = true := by decide +kernel
theorem part_gsoi : scan (.fork initial deck) 14 f_gsoi 4 9586 7948 = true := by decide +kernel
theorem part_gsoj : scan (.fork initial deck) 14 f_gsoj 4 10586 7949 = true := by decide +kernel
theorem part_gsor : scan (.fork initial deck) 14 f_gsor 4 18586 7957 = true := by decide +kernel
theorem part_gso : scan (.fork initial deck) 15 f_gso 3 1586 794 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gsoa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsoc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsoe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsog
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsoi
  · apply takeCell
    · decide +kernel
    · exact part_gsoj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsor
  · decide +kernel

theorem part_gsq : scan (.fork initial deck) 15 f_gsq 3 1786 796 = true := by decide +kernel
theorem part_gsrk : scan (.fork initial deck) 14 f_gsrk 4 11886 7980 = true := by decide +kernel
theorem part_gsrl : scan (.fork initial deck) 14 f_gsrl 4 12886 7981 = true := by decide +kernel
theorem part_gsro : scan (.fork initial deck) 14 f_gsro 4 15886 7984 = true := by decide +kernel
theorem part_gsrp : scan (.fork initial deck) 14 f_gsrp 4 16886 7985 = true := by decide +kernel
theorem part_gsrq : scan (.fork initial deck) 14 f_gsrq 4 17886 7986 = true := by decide +kernel
theorem part_gsr : scan (.fork initial deck) 15 f_gsr 3 1886 797 = true := by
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
    · exact part_gsrk
  · apply takeCell
    · decide +kernel
    · exact part_gsrl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsro
  · apply takeCell
    · decide +kernel
    · exact part_gsrp
  · apply takeCell
    · decide +kernel
    · exact part_gsrq
  · decide +kernel
  · decide +kernel

theorem part_gssh : scan (.fork initial deck) 14 f_gssh 4 8986 7987 = true := by decide +kernel
theorem part_gssi : scan (.fork initial deck) 14 f_gssi 4 9986 7988 = true := by decide +kernel
theorem part_gssl : scan (.fork initial deck) 14 f_gssl 4 12986 7991 = true := by decide +kernel
theorem part_gssq : scan (.fork initial deck) 14 f_gssq 4 17986 7996 = true := by decide +kernel
theorem part_gss : scan (.fork initial deck) 15 f_gss 3 1986 798 = true := by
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
    · exact part_gssh
  · apply takeCell
    · decide +kernel
    · exact part_gssi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gssl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gssq
  · decide +kernel
  · decide +kernel

theorem part_gs : scan (.fork initial deck) 16 f_gs 2 186 78 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_gsa
  · apply takeCell
    · decide +kernel
    · exact part_gsb
  · apply takeCell
    · decide +kernel
    · exact part_gsc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gse
  · apply takeCell
    · decide +kernel
    · exact part_gsf
  · apply takeCell
    · decide +kernel
    · exact part_gsg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsj
  · apply takeCell
    · decide +kernel
    · exact part_gsk
  · apply takeCell
    · decide +kernel
    · exact part_gsl
  · apply takeCell
    · decide +kernel
    · exact part_gsm
  · apply takeCell
    · decide +kernel
    · exact part_gsn
  · apply takeCell
    · decide +kernel
    · exact part_gso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_gsq
  · apply takeCell
    · decide +kernel
    · exact part_gsr
  · apply takeCell
    · decide +kernel
    · exact part_gss

theorem part_g : scan (.fork initial deck) 17 f_g 1 6 6 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ga
  · apply takeCell
    · decide +kernel
    · exact part_gb
  · apply takeCell
    · decide +kernel
    · exact part_gc
  · apply takeCell
    · decide +kernel
    · exact part_gd
  · apply takeCell
    · decide +kernel
    · exact part_ge
  · apply takeCell
    · decide +kernel
    · exact part_gf
  · apply takeCell
    · decide +kernel
    · exact part_gg
  · apply takeCell
    · decide +kernel
    · exact part_gh
  · apply takeCell
    · decide +kernel
    · exact part_gi
  · apply takeCell
    · decide +kernel
    · exact part_gj
  · apply takeCell
    · decide +kernel
    · exact part_gk
  · apply takeCell
    · decide +kernel
    · exact part_gl
  · apply takeCell
    · decide +kernel
    · exact part_gm
  · apply takeCell
    · decide +kernel
    · exact part_gn
  · apply takeCell
    · decide +kernel
    · exact part_go
  · apply takeCell
    · decide +kernel
    · exact part_gp
  · apply takeCell
    · decide +kernel
    · exact part_gq
  · apply takeCell
    · decide +kernel
    · exact part_gr
  · apply takeCell
    · decide +kernel
    · exact part_gs

end FourPhase.Prefix.Exacts
