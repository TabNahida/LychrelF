import PeakTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Peaks
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_oaa : scan (.fork initial deck) 15 f_oaa 3 14 1400 = true := by decide +kernel
theorem part_oae : scan (.fork initial deck) 15 f_oae 3 414 1404 = true := by decide +kernel
theorem part_oak : scan (.fork initial deck) 15 f_oak 3 1014 1410 = true := by decide +kernel
theorem part_oam : scan (.fork initial deck) 15 f_oam 3 1214 1412 = true := by decide +kernel
theorem part_oas : scan (.fork initial deck) 15 f_oas 3 1814 1418 = true := by decide +kernel
theorem part_oa : scan (.fork initial deck) 16 f_oa 2 14 140 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oaa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oas

theorem part_obj : scan (.fork initial deck) 15 f_obj 3 924 1419 = true := by decide +kernel
theorem part_obk : scan (.fork initial deck) 15 f_obk 3 1024 1420 = true := by decide +kernel
theorem part_obl : scan (.fork initial deck) 15 f_obl 3 1124 1421 = true := by decide +kernel
theorem part_oboj : scan (.fork initial deck) 14 f_oboj 4 10424 14249 = true := by decide +kernel
theorem part_obok : scan (.fork initial deck) 14 f_obok 4 11424 14250 = true := by decide +kernel
theorem part_obol : scan (.fork initial deck) 14 f_obol 4 12424 14251 = true := by decide +kernel
theorem part_obon : scan (.fork initial deck) 14 f_obon 4 14424 14253 = true := by decide +kernel
theorem part_obos : scan (.fork initial deck) 14 f_obos 4 19424 14258 = true := by decide +kernel
theorem part_obo : scan (.fork initial deck) 15 f_obo 3 1424 1424 = true := by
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
    · exact part_oboj
  · apply takeCell
    · decide +kernel
    · exact part_obok
  · apply takeCell
    · decide +kernel
    · exact part_obol
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_obon
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_obos

theorem part_obp : scan (.fork initial deck) 15 f_obp 3 1524 1425 = true := by decide +kernel
theorem part_obq : scan (.fork initial deck) 15 f_obq 3 1624 1426 = true := by decide +kernel
theorem part_obr : scan (.fork initial deck) 15 f_obr 3 1724 1427 = true := by decide +kernel
theorem part_ob : scan (.fork initial deck) 16 f_ob 2 24 141 = true := by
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
    · exact part_obj
  · apply takeCell
    · decide +kernel
    · exact part_obk
  · apply takeCell
    · decide +kernel
    · exact part_obl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_obo
  · apply takeCell
    · decide +kernel
    · exact part_obp
  · apply takeCell
    · decide +kernel
    · exact part_obq
  · apply takeCell
    · decide +kernel
    · exact part_obr
  · decide +kernel

theorem part_oca : scan (.fork initial deck) 15 f_oca 3 34 1420 = true := by decide +kernel
theorem part_occm : scan (.fork initial deck) 14 f_occm 4 12234 14232 = true := by decide +kernel
theorem part_occn : scan (.fork initial deck) 14 f_occn 4 13234 14233 = true := by decide +kernel
theorem part_occo : scan (.fork initial deck) 14 f_occo 4 14234 14234 = true := by decide +kernel
theorem part_occs : scan (.fork initial deck) 14 f_occs 4 18234 14238 = true := by decide +kernel
theorem part_occ : scan (.fork initial deck) 15 f_occ 3 234 1422 = true := by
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
    · exact part_occm
  · apply takeCell
    · decide +kernel
    · exact part_occn
  · apply takeCell
    · decide +kernel
    · exact part_occo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_occs

theorem part_ocde : scan (.fork initial deck) 14 f_ocde 4 4334 14234 = true := by decide +kernel
theorem part_ocdh : scan (.fork initial deck) 14 f_ocdh 4 7334 14237 = true := by decide +kernel
theorem part_ocdj : scan (.fork initial deck) 14 f_ocdj 4 9334 14239 = true := by decide +kernel
theorem part_ocdk : scan (.fork initial deck) 14 f_ocdk 4 10334 14240 = true := by decide +kernel
theorem part_ocdl : scan (.fork initial deck) 14 f_ocdl 4 11334 14241 = true := by decide +kernel
theorem part_ocd : scan (.fork initial deck) 15 f_ocd 3 334 1423 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocde
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocdj
  · apply takeCell
    · decide +kernel
    · exact part_ocdk
  · apply takeCell
    · decide +kernel
    · exact part_ocdl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ocea : scan (.fork initial deck) 14 f_ocea 4 434 14240 = true := by decide +kernel
theorem part_oceb : scan (.fork initial deck) 14 f_oceb 4 1434 14241 = true := by decide +kernel
theorem part_ocec : scan (.fork initial deck) 14 f_ocec 4 2434 14242 = true := by decide +kernel
theorem part_oced : scan (.fork initial deck) 14 f_oced 4 3434 14243 = true := by decide +kernel
theorem part_ocee : scan (.fork initial deck) 14 f_ocee 4 4434 14244 = true := by decide +kernel
theorem part_ocef : scan (.fork initial deck) 14 f_ocef 4 5434 14245 = true := by decide +kernel
theorem part_ocei : scan (.fork initial deck) 14 f_ocei 4 8434 14248 = true := by decide +kernel
theorem part_ocek : scan (.fork initial deck) 14 f_ocek 4 10434 14250 = true := by decide +kernel
theorem part_ocemc : scan (.fork initial deck) 13 f_ocemc 5 32434 142522 = true := by decide +kernel
theorem part_ocemi : scan (.fork initial deck) 13 f_ocemi 5 92434 142528 = true := by decide +kernel
theorem part_oceml : scan (.fork initial deck) 13 f_oceml 5 122434 142531 = true := by decide +kernel
theorem part_ocemm : scan (.fork initial deck) 13 f_ocemm 5 132434 142532 = true := by decide +kernel
theorem part_ocemq : scan (.fork initial deck) 13 f_ocemq 5 172434 142536 = true := by decide +kernel
theorem part_ocem : scan (.fork initial deck) 14 f_ocem 4 12434 14252 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocemc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocemi
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oceml
  · apply takeCell
    · decide +kernel
    · exact part_ocemm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocemq
  · decide +kernel
  · decide +kernel

theorem part_ocen : scan (.fork initial deck) 14 f_ocen 4 13434 14253 = true := by decide +kernel
theorem part_oceo : scan (.fork initial deck) 14 f_oceo 4 14434 14254 = true := by decide +kernel
theorem part_oce : scan (.fork initial deck) 15 f_oce 3 434 1424 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ocea
  · apply takeCell
    · decide +kernel
    · exact part_oceb
  · apply takeCell
    · decide +kernel
    · exact part_ocec
  · apply takeCell
    · decide +kernel
    · exact part_oced
  · apply takeCell
    · decide +kernel
    · exact part_ocee
  · apply takeCell
    · decide +kernel
    · exact part_ocef
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocem
  · apply takeCell
    · decide +kernel
    · exact part_ocen
  · apply takeCell
    · decide +kernel
    · exact part_oceo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ocg : scan (.fork initial deck) 15 f_ocg 3 634 1426 = true := by decide +kernel
theorem part_ocha : scan (.fork initial deck) 14 f_ocha 4 734 14270 = true := by decide +kernel
theorem part_ochb : scan (.fork initial deck) 14 f_ochb 4 1734 14271 = true := by decide +kernel
theorem part_ochc : scan (.fork initial deck) 14 f_ochc 4 2734 14272 = true := by decide +kernel
theorem part_ochj : scan (.fork initial deck) 14 f_ochj 4 9734 14279 = true := by decide +kernel
theorem part_ochk : scan (.fork initial deck) 14 f_ochk 4 10734 14280 = true := by decide +kernel
theorem part_ochl : scan (.fork initial deck) 14 f_ochl 4 11734 14281 = true := by decide +kernel
theorem part_ochp : scan (.fork initial deck) 14 f_ochp 4 15734 14285 = true := by decide +kernel
theorem part_ochq : scan (.fork initial deck) 14 f_ochq 4 16734 14286 = true := by decide +kernel
theorem part_och : scan (.fork initial deck) 15 f_och 3 734 1427 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ocha
  · apply takeCell
    · decide +kernel
    · exact part_ochb
  · apply takeCell
    · decide +kernel
    · exact part_ochc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ochj
  · apply takeCell
    · decide +kernel
    · exact part_ochk
  · apply takeCell
    · decide +kernel
    · exact part_ochl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ochp
  · apply takeCell
    · decide +kernel
    · exact part_ochq
  · decide +kernel
  · decide +kernel

theorem part_ocie : scan (.fork initial deck) 14 f_ocie 4 4834 14284 = true := by decide +kernel
theorem part_ocif : scan (.fork initial deck) 14 f_ocif 4 5834 14285 = true := by decide +kernel
theorem part_ocih : scan (.fork initial deck) 14 f_ocih 4 7834 14287 = true := by decide +kernel
theorem part_ocii : scan (.fork initial deck) 14 f_ocii 4 8834 14288 = true := by decide +kernel
theorem part_ocij : scan (.fork initial deck) 14 f_ocij 4 9834 14289 = true := by decide +kernel
theorem part_ocik : scan (.fork initial deck) 14 f_ocik 4 10834 14290 = true := by decide +kernel
theorem part_ocim : scan (.fork initial deck) 14 f_ocim 4 12834 14292 = true := by decide +kernel
theorem part_ocin : scan (.fork initial deck) 14 f_ocin 4 13834 14293 = true := by decide +kernel
theorem part_ociq : scan (.fork initial deck) 14 f_ociq 4 16834 14296 = true := by decide +kernel
theorem part_oci : scan (.fork initial deck) 15 f_oci 3 834 1428 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocie
  · apply takeCell
    · decide +kernel
    · exact part_ocif
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocih
  · apply takeCell
    · decide +kernel
    · exact part_ocii
  · apply takeCell
    · decide +kernel
    · exact part_ocij
  · apply takeCell
    · decide +kernel
    · exact part_ocik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocim
  · apply takeCell
    · decide +kernel
    · exact part_ocin
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ociq
  · decide +kernel
  · decide +kernel

theorem part_ock : scan (.fork initial deck) 15 f_ock 3 1034 1430 = true := by decide +kernel
theorem part_oclh : scan (.fork initial deck) 14 f_oclh 4 8134 14317 = true := by decide +kernel
theorem part_oclj : scan (.fork initial deck) 14 f_oclj 4 10134 14319 = true := by decide +kernel
theorem part_oclo : scan (.fork initial deck) 14 f_oclo 4 15134 14324 = true := by decide +kernel
theorem part_oclp : scan (.fork initial deck) 14 f_oclp 4 16134 14325 = true := by decide +kernel
theorem part_oclq : scan (.fork initial deck) 14 f_oclq 4 17134 14326 = true := by decide +kernel
theorem part_ocl : scan (.fork initial deck) 15 f_ocl 3 1134 1431 = true := by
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
    · exact part_oclh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oclj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oclo
  · apply takeCell
    · decide +kernel
    · exact part_oclp
  · apply takeCell
    · decide +kernel
    · exact part_oclq
  · decide +kernel
  · decide +kernel

theorem part_ocma : scan (.fork initial deck) 14 f_ocma 4 1234 14320 = true := by decide +kernel
theorem part_ocmd : scan (.fork initial deck) 14 f_ocmd 4 4234 14323 = true := by decide +kernel
theorem part_ocme : scan (.fork initial deck) 14 f_ocme 4 5234 14324 = true := by decide +kernel
theorem part_ocmk : scan (.fork initial deck) 14 f_ocmk 4 11234 14330 = true := by decide +kernel
theorem part_ocml : scan (.fork initial deck) 14 f_ocml 4 12234 14331 = true := by decide +kernel
theorem part_ocmm : scan (.fork initial deck) 14 f_ocmm 4 13234 14332 = true := by decide +kernel
theorem part_ocmn : scan (.fork initial deck) 14 f_ocmn 4 14234 14333 = true := by decide +kernel
theorem part_ocmq : scan (.fork initial deck) 14 f_ocmq 4 17234 14336 = true := by decide +kernel
theorem part_ocm : scan (.fork initial deck) 15 f_ocm 3 1234 1432 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ocma
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocmd
  · apply takeCell
    · decide +kernel
    · exact part_ocme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocmk
  · apply takeCell
    · decide +kernel
    · exact part_ocml
  · apply takeCell
    · decide +kernel
    · exact part_ocmm
  · apply takeCell
    · decide +kernel
    · exact part_ocmn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocmq
  · decide +kernel
  · decide +kernel

theorem part_ocnba : scan (.fork initial deck) 13 f_ocnba 5 2334 143310 = true := by decide +kernel
theorem part_ocnbn : scan (.fork initial deck) 13 f_ocnbn 5 132334 143323 = true := by decide +kernel
theorem part_ocnbo : scan (.fork initial deck) 13 f_ocnbo 5 142334 143324 = true := by decide +kernel
theorem part_ocnb : scan (.fork initial deck) 14 f_ocnb 4 2334 14331 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ocnba
  · decide +kernel
  · decide +kernel
  · decide +kernel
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
    · exact part_ocnbn
  · apply takeCell
    · decide +kernel
    · exact part_ocnbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ocnd : scan (.fork initial deck) 14 f_ocnd 4 4334 14333 = true := by decide +kernel
theorem part_ocn : scan (.fork initial deck) 15 f_ocn 3 1334 1433 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocnb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocnd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_oco : scan (.fork initial deck) 15 f_oco 3 1434 1434 = true := by decide +kernel
theorem part_ocpf : scan (.fork initial deck) 14 f_ocpf 4 6534 14355 = true := by decide +kernel
theorem part_ocpg : scan (.fork initial deck) 14 f_ocpg 4 7534 14356 = true := by decide +kernel
theorem part_ocph : scan (.fork initial deck) 14 f_ocph 4 8534 14357 = true := by decide +kernel
theorem part_ocpj : scan (.fork initial deck) 14 f_ocpj 4 10534 14359 = true := by decide +kernel
theorem part_ocpk : scan (.fork initial deck) 14 f_ocpk 4 11534 14360 = true := by decide +kernel
theorem part_ocpm : scan (.fork initial deck) 14 f_ocpm 4 13534 14362 = true := by decide +kernel
theorem part_ocpo : scan (.fork initial deck) 14 f_ocpo 4 15534 14364 = true := by decide +kernel
theorem part_ocpq : scan (.fork initial deck) 14 f_ocpq 4 17534 14366 = true := by decide +kernel
theorem part_ocp : scan (.fork initial deck) 15 f_ocp 3 1534 1435 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocpf
  · apply takeCell
    · decide +kernel
    · exact part_ocpg
  · apply takeCell
    · decide +kernel
    · exact part_ocph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocpj
  · apply takeCell
    · decide +kernel
    · exact part_ocpk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocpm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocpo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocpq
  · decide +kernel
  · decide +kernel

theorem part_ocqa : scan (.fork initial deck) 14 f_ocqa 4 1634 14360 = true := by decide +kernel
theorem part_ocqc : scan (.fork initial deck) 14 f_ocqc 4 3634 14362 = true := by decide +kernel
theorem part_ocqd : scan (.fork initial deck) 14 f_ocqd 4 4634 14363 = true := by decide +kernel
theorem part_ocqe : scan (.fork initial deck) 14 f_ocqe 4 5634 14364 = true := by decide +kernel
theorem part_ocqh : scan (.fork initial deck) 14 f_ocqh 4 8634 14367 = true := by decide +kernel
theorem part_ocqid : scan (.fork initial deck) 13 f_ocqid 5 39634 143683 = true := by decide +kernel
theorem part_ocqie : scan (.fork initial deck) 13 f_ocqie 5 49634 143684 = true := by decide +kernel
theorem part_ocqim : scan (.fork initial deck) 13 f_ocqim 5 129634 143692 = true := by decide +kernel
theorem part_ocqi : scan (.fork initial deck) 14 f_ocqi 4 9634 14368 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocqid
  · apply takeCell
    · decide +kernel
    · exact part_ocqie
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocqim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ocqj : scan (.fork initial deck) 14 f_ocqj 4 10634 14369 = true := by decide +kernel
theorem part_ocqk : scan (.fork initial deck) 14 f_ocqk 4 11634 14370 = true := by decide +kernel
theorem part_ocql : scan (.fork initial deck) 14 f_ocql 4 12634 14371 = true := by decide +kernel
theorem part_ocqm : scan (.fork initial deck) 14 f_ocqm 4 13634 14372 = true := by decide +kernel
theorem part_ocqq : scan (.fork initial deck) 14 f_ocqq 4 17634 14376 = true := by decide +kernel
theorem part_ocqr : scan (.fork initial deck) 14 f_ocqr 4 18634 14377 = true := by decide +kernel
theorem part_ocqs : scan (.fork initial deck) 14 f_ocqs 4 19634 14378 = true := by decide +kernel
theorem part_ocq : scan (.fork initial deck) 15 f_ocq 3 1634 1436 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ocqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocqc
  · apply takeCell
    · decide +kernel
    · exact part_ocqd
  · apply takeCell
    · decide +kernel
    · exact part_ocqe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocqh
  · apply takeCell
    · decide +kernel
    · exact part_ocqi
  · apply takeCell
    · decide +kernel
    · exact part_ocqj
  · apply takeCell
    · decide +kernel
    · exact part_ocqk
  · apply takeCell
    · decide +kernel
    · exact part_ocql
  · apply takeCell
    · decide +kernel
    · exact part_ocqm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocqq
  · apply takeCell
    · decide +kernel
    · exact part_ocqr
  · apply takeCell
    · decide +kernel
    · exact part_ocqs

theorem part_ocr : scan (.fork initial deck) 15 f_ocr 3 1734 1437 = true := by decide +kernel
theorem part_oc : scan (.fork initial deck) 16 f_oc 2 34 142 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_occ
  · apply takeCell
    · decide +kernel
    · exact part_ocd
  · apply takeCell
    · decide +kernel
    · exact part_oce
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ocg
  · apply takeCell
    · decide +kernel
    · exact part_och
  · apply takeCell
    · decide +kernel
    · exact part_oci
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ock
  · apply takeCell
    · decide +kernel
    · exact part_ocl
  · apply takeCell
    · decide +kernel
    · exact part_ocm
  · apply takeCell
    · decide +kernel
    · exact part_ocn
  · apply takeCell
    · decide +kernel
    · exact part_oco
  · apply takeCell
    · decide +kernel
    · exact part_ocp
  · apply takeCell
    · decide +kernel
    · exact part_ocq
  · apply takeCell
    · decide +kernel
    · exact part_ocr
  · decide +kernel

theorem part_odad : scan (.fork initial deck) 14 f_odad 4 3044 14303 = true := by decide +kernel
theorem part_odae : scan (.fork initial deck) 14 f_odae 4 4044 14304 = true := by decide +kernel
theorem part_odaf : scan (.fork initial deck) 14 f_odaf 4 5044 14305 = true := by decide +kernel
theorem part_odam : scan (.fork initial deck) 14 f_odam 4 12044 14312 = true := by decide +kernel
theorem part_odan : scan (.fork initial deck) 14 f_odan 4 13044 14313 = true := by decide +kernel
theorem part_odao : scan (.fork initial deck) 14 f_odao 4 14044 14314 = true := by decide +kernel
theorem part_odaq : scan (.fork initial deck) 14 f_odaq 4 16044 14316 = true := by decide +kernel
theorem part_oda : scan (.fork initial deck) 15 f_oda 3 44 1430 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odad
  · apply takeCell
    · decide +kernel
    · exact part_odae
  · apply takeCell
    · decide +kernel
    · exact part_odaf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odam
  · apply takeCell
    · decide +kernel
    · exact part_odan
  · apply takeCell
    · decide +kernel
    · exact part_odao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odaq
  · decide +kernel
  · decide +kernel

theorem part_odb : scan (.fork initial deck) 15 f_odb 3 144 1431 = true := by decide +kernel
theorem part_odd : scan (.fork initial deck) 15 f_odd 3 344 1433 = true := by decide +kernel
theorem part_odei : scan (.fork initial deck) 14 f_odei 4 8444 14348 = true := by decide +kernel
theorem part_odem : scan (.fork initial deck) 14 f_odem 4 12444 14352 = true := by decide +kernel
theorem part_oden : scan (.fork initial deck) 14 f_oden 4 13444 14353 = true := by decide +kernel
theorem part_odeq : scan (.fork initial deck) 14 f_odeq 4 16444 14356 = true := by decide +kernel
theorem part_ode : scan (.fork initial deck) 15 f_ode 3 444 1434 = true := by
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
    · exact part_odei
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odem
  · apply takeCell
    · decide +kernel
    · exact part_oden
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odeq
  · decide +kernel
  · decide +kernel

theorem part_odf : scan (.fork initial deck) 15 f_odf 3 544 1435 = true := by decide +kernel
theorem part_odi : scan (.fork initial deck) 15 f_odi 3 844 1438 = true := by decide +kernel
theorem part_odj : scan (.fork initial deck) 15 f_odj 3 944 1439 = true := by decide +kernel
theorem part_odk : scan (.fork initial deck) 15 f_odk 3 1044 1440 = true := by decide +kernel
theorem part_od : scan (.fork initial deck) 16 f_od 2 44 143 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oda
  · apply takeCell
    · decide +kernel
    · exact part_odb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odd
  · apply takeCell
    · decide +kernel
    · exact part_ode
  · apply takeCell
    · decide +kernel
    · exact part_odf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_odi
  · apply takeCell
    · decide +kernel
    · exact part_odj
  · apply takeCell
    · decide +kernel
    · exact part_odk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_oea : scan (.fork initial deck) 15 f_oea 3 54 1440 = true := by decide +kernel
theorem part_oee : scan (.fork initial deck) 15 f_oee 3 454 1444 = true := by decide +kernel
theorem part_oek : scan (.fork initial deck) 15 f_oek 3 1054 1450 = true := by decide +kernel
theorem part_oeo : scan (.fork initial deck) 15 f_oeo 3 1454 1454 = true := by decide +kernel
theorem part_oes : scan (.fork initial deck) 15 f_oes 3 1854 1458 = true := by decide +kernel
theorem part_oe : scan (.fork initial deck) 16 f_oe 2 54 144 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oea
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oeo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oes

theorem part_of : scan (.fork initial deck) 16 f_of 2 64 145 = true := by decide +kernel
theorem part_oge : scan (.fork initial deck) 15 f_oge 3 474 1464 = true := by decide +kernel
theorem part_ogg : scan (.fork initial deck) 15 f_ogg 3 674 1466 = true := by decide +kernel
theorem part_ogh : scan (.fork initial deck) 15 f_ogh 3 774 1467 = true := by decide +kernel
theorem part_ogi : scan (.fork initial deck) 15 f_ogi 3 874 1468 = true := by decide +kernel
theorem part_ogm : scan (.fork initial deck) 15 f_ogm 3 1274 1472 = true := by decide +kernel
theorem part_ogo : scan (.fork initial deck) 15 f_ogo 3 1474 1474 = true := by decide +kernel
theorem part_ogq : scan (.fork initial deck) 15 f_ogq 3 1674 1476 = true := by decide +kernel
theorem part_ogs : scan (.fork initial deck) 15 f_ogs 3 1874 1478 = true := by decide +kernel
theorem part_og : scan (.fork initial deck) 16 f_og 2 74 146 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ogg
  · apply takeCell
    · decide +kernel
    · exact part_ogh
  · apply takeCell
    · decide +kernel
    · exact part_ogi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ogm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ogo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ogq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ogs

theorem part_oh : scan (.fork initial deck) 16 f_oh 2 84 147 = true := by decide +kernel
theorem part_oi : scan (.fork initial deck) 16 f_oi 2 94 148 = true := by decide +kernel
theorem part_oj : scan (.fork initial deck) 16 f_oj 2 104 149 = true := by decide +kernel
theorem part_oka : scan (.fork initial deck) 15 f_oka 3 114 1500 = true := by decide +kernel
theorem part_okc : scan (.fork initial deck) 15 f_okc 3 314 1502 = true := by decide +kernel
theorem part_okd : scan (.fork initial deck) 15 f_okd 3 414 1503 = true := by decide +kernel
theorem part_okea : scan (.fork initial deck) 14 f_okea 4 514 15040 = true := by decide +kernel
theorem part_okeb : scan (.fork initial deck) 14 f_okeb 4 1514 15041 = true := by decide +kernel
theorem part_okec : scan (.fork initial deck) 14 f_okec 4 2514 15042 = true := by decide +kernel
theorem part_okee : scan (.fork initial deck) 14 f_okee 4 4514 15044 = true := by decide +kernel
theorem part_oke : scan (.fork initial deck) 15 f_oke 3 514 1504 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_okea
  · apply takeCell
    · decide +kernel
    · exact part_okeb
  · apply takeCell
    · decide +kernel
    · exact part_okec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_okg : scan (.fork initial deck) 15 f_okg 3 714 1506 = true := by decide +kernel
theorem part_okh : scan (.fork initial deck) 15 f_okh 3 814 1507 = true := by decide +kernel
theorem part_oki : scan (.fork initial deck) 15 f_oki 3 914 1508 = true := by decide +kernel
theorem part_okk : scan (.fork initial deck) 15 f_okk 3 1114 1510 = true := by decide +kernel
theorem part_okmd : scan (.fork initial deck) 14 f_okmd 4 4314 15123 = true := by decide +kernel
theorem part_okme : scan (.fork initial deck) 14 f_okme 4 5314 15124 = true := by decide +kernel
theorem part_okmi : scan (.fork initial deck) 14 f_okmi 4 9314 15128 = true := by decide +kernel
theorem part_okmm : scan (.fork initial deck) 14 f_okmm 4 13314 15132 = true := by decide +kernel
theorem part_okm : scan (.fork initial deck) 15 f_okm 3 1314 1512 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okmd
  · apply takeCell
    · decide +kernel
    · exact part_okme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okmi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okmm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_oko : scan (.fork initial deck) 15 f_oko 3 1514 1514 = true := by decide +kernel
theorem part_okp : scan (.fork initial deck) 15 f_okp 3 1614 1515 = true := by decide +kernel
theorem part_okq : scan (.fork initial deck) 15 f_okq 3 1714 1516 = true := by decide +kernel
theorem part_oks : scan (.fork initial deck) 15 f_oks 3 1914 1518 = true := by decide +kernel
theorem part_ok : scan (.fork initial deck) 16 f_ok 2 114 150 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okc
  · apply takeCell
    · decide +kernel
    · exact part_okd
  · apply takeCell
    · decide +kernel
    · exact part_oke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okg
  · apply takeCell
    · decide +kernel
    · exact part_okh
  · apply takeCell
    · decide +kernel
    · exact part_oki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_okm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oko
  · apply takeCell
    · decide +kernel
    · exact part_okp
  · apply takeCell
    · decide +kernel
    · exact part_okq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oks

theorem part_olae : scan (.fork initial deck) 14 f_olae 4 4124 15104 = true := by decide +kernel
theorem part_olaf : scan (.fork initial deck) 14 f_olaf 4 5124 15105 = true := by decide +kernel
theorem part_olag : scan (.fork initial deck) 14 f_olag 4 6124 15106 = true := by decide +kernel
theorem part_olaj : scan (.fork initial deck) 14 f_olaj 4 9124 15109 = true := by decide +kernel
theorem part_olam : scan (.fork initial deck) 14 f_olam 4 12124 15112 = true := by decide +kernel
theorem part_olan : scan (.fork initial deck) 14 f_olan 4 13124 15113 = true := by decide +kernel
theorem part_olao : scan (.fork initial deck) 14 f_olao 4 14124 15114 = true := by decide +kernel
theorem part_olaq : scan (.fork initial deck) 14 f_olaq 4 16124 15116 = true := by decide +kernel
theorem part_ola : scan (.fork initial deck) 15 f_ola 3 124 1510 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olae
  · apply takeCell
    · decide +kernel
    · exact part_olaf
  · apply takeCell
    · decide +kernel
    · exact part_olag
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olaj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olam
  · apply takeCell
    · decide +kernel
    · exact part_olan
  · apply takeCell
    · decide +kernel
    · exact part_olao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olaq
  · decide +kernel
  · decide +kernel

theorem part_olb : scan (.fork initial deck) 15 f_olb 3 224 1511 = true := by decide +kernel
theorem part_oldl : scan (.fork initial deck) 14 f_oldl 4 11424 15141 = true := by decide +kernel
theorem part_oldm : scan (.fork initial deck) 14 f_oldm 4 12424 15142 = true := by decide +kernel
theorem part_oldn : scan (.fork initial deck) 14 f_oldn 4 13424 15143 = true := by decide +kernel
theorem part_oldp : scan (.fork initial deck) 14 f_oldp 4 15424 15145 = true := by decide +kernel
theorem part_oldq : scan (.fork initial deck) 14 f_oldq 4 16424 15146 = true := by decide +kernel
theorem part_oldr : scan (.fork initial deck) 14 f_oldr 4 17424 15147 = true := by decide +kernel
theorem part_old : scan (.fork initial deck) 15 f_old 3 424 1513 = true := by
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
    · exact part_oldl
  · apply takeCell
    · decide +kernel
    · exact part_oldm
  · apply takeCell
    · decide +kernel
    · exact part_oldn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oldp
  · apply takeCell
    · decide +kernel
    · exact part_oldq
  · apply takeCell
    · decide +kernel
    · exact part_oldr
  · decide +kernel

theorem part_oleb : scan (.fork initial deck) 14 f_oleb 4 1524 15141 = true := by decide +kernel
theorem part_olee : scan (.fork initial deck) 14 f_olee 4 4524 15144 = true := by decide +kernel
theorem part_olef : scan (.fork initial deck) 14 f_olef 4 5524 15145 = true := by decide +kernel
theorem part_olei : scan (.fork initial deck) 14 f_olei 4 8524 15148 = true := by decide +kernel
theorem part_olek : scan (.fork initial deck) 14 f_olek 4 10524 15150 = true := by decide +kernel
theorem part_olem : scan (.fork initial deck) 14 f_olem 4 12524 15152 = true := by decide +kernel
theorem part_olen : scan (.fork initial deck) 14 f_olen 4 13524 15153 = true := by decide +kernel
theorem part_oleo : scan (.fork initial deck) 14 f_oleo 4 14524 15154 = true := by decide +kernel
theorem part_ole : scan (.fork initial deck) 15 f_ole 3 524 1514 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oleb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olee
  · apply takeCell
    · decide +kernel
    · exact part_olef
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olem
  · apply takeCell
    · decide +kernel
    · exact part_olen
  · apply takeCell
    · decide +kernel
    · exact part_oleo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_olf : scan (.fork initial deck) 15 f_olf 3 624 1515 = true := by decide +kernel
theorem part_olh : scan (.fork initial deck) 15 f_olh 3 824 1517 = true := by decide +kernel
theorem part_oljj : scan (.fork initial deck) 14 f_oljj 4 10024 15199 = true := by decide +kernel
theorem part_oljl : scan (.fork initial deck) 14 f_oljl 4 12024 15201 = true := by decide +kernel
theorem part_oljo : scan (.fork initial deck) 14 f_oljo 4 15024 15204 = true := by decide +kernel
theorem part_oljp : scan (.fork initial deck) 14 f_oljp 4 16024 15205 = true := by decide +kernel
theorem part_oljq : scan (.fork initial deck) 14 f_oljq 4 17024 15206 = true := by decide +kernel
theorem part_olj : scan (.fork initial deck) 15 f_olj 3 1024 1519 = true := by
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
    · exact part_oljj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oljl
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oljo
  · apply takeCell
    · decide +kernel
    · exact part_oljp
  · apply takeCell
    · decide +kernel
    · exact part_oljq
  · decide +kernel
  · decide +kernel

theorem part_oll : scan (.fork initial deck) 15 f_oll 3 1224 1521 = true := by decide +kernel
theorem part_olm : scan (.fork initial deck) 15 f_olm 3 1324 1522 = true := by decide +kernel
theorem part_oln : scan (.fork initial deck) 15 f_oln 3 1424 1523 = true := by decide +kernel
theorem part_olo : scan (.fork initial deck) 15 f_olo 3 1524 1524 = true := by decide +kernel
theorem part_olp : scan (.fork initial deck) 15 f_olp 3 1624 1525 = true := by decide +kernel
theorem part_olq : scan (.fork initial deck) 15 f_olq 3 1724 1526 = true := by decide +kernel
theorem part_olr : scan (.fork initial deck) 15 f_olr 3 1824 1527 = true := by decide +kernel
theorem part_ol : scan (.fork initial deck) 16 f_ol 2 124 151 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ola
  · apply takeCell
    · decide +kernel
    · exact part_olb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_old
  · apply takeCell
    · decide +kernel
    · exact part_ole
  · apply takeCell
    · decide +kernel
    · exact part_olf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_olj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oll
  · apply takeCell
    · decide +kernel
    · exact part_olm
  · apply takeCell
    · decide +kernel
    · exact part_oln
  · apply takeCell
    · decide +kernel
    · exact part_olo
  · apply takeCell
    · decide +kernel
    · exact part_olp
  · apply takeCell
    · decide +kernel
    · exact part_olq
  · apply takeCell
    · decide +kernel
    · exact part_olr
  · decide +kernel

theorem part_om : scan (.fork initial deck) 16 f_om 2 134 152 = true := by decide +kernel
theorem part_on : scan (.fork initial deck) 16 f_on 2 144 153 = true := by decide +kernel
theorem part_ooaa : scan (.fork initial deck) 14 f_ooaa 4 154 15400 = true := by decide +kernel
theorem part_ooac : scan (.fork initial deck) 14 f_ooac 4 2154 15402 = true := by decide +kernel
theorem part_ooae : scan (.fork initial deck) 14 f_ooae 4 4154 15404 = true := by decide +kernel
theorem part_ooai : scan (.fork initial deck) 14 f_ooai 4 8154 15408 = true := by decide +kernel
theorem part_ooak : scan (.fork initial deck) 14 f_ooak 4 10154 15410 = true := by decide +kernel
theorem part_ooao : scan (.fork initial deck) 14 f_ooao 4 14154 15414 = true := by decide +kernel
theorem part_ooap : scan (.fork initial deck) 14 f_ooap 4 15154 15415 = true := by decide +kernel
theorem part_ooa : scan (.fork initial deck) 15 f_ooa 3 154 1540 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ooaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooae
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooao
  · apply takeCell
    · decide +kernel
    · exact part_ooap
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_oob : scan (.fork initial deck) 15 f_oob 3 254 1541 = true := by decide +kernel
theorem part_ooc : scan (.fork initial deck) 15 f_ooc 3 354 1542 = true := by decide +kernel
theorem part_ooe : scan (.fork initial deck) 15 f_ooe 3 554 1544 = true := by decide +kernel
theorem part_oog : scan (.fork initial deck) 15 f_oog 3 754 1546 = true := by decide +kernel
theorem part_ooi : scan (.fork initial deck) 15 f_ooi 3 954 1548 = true := by decide +kernel
theorem part_ooj : scan (.fork initial deck) 15 f_ooj 3 1054 1549 = true := by decide +kernel
theorem part_ook : scan (.fork initial deck) 15 f_ook 3 1154 1550 = true := by decide +kernel
theorem part_ool : scan (.fork initial deck) 15 f_ool 3 1254 1551 = true := by decide +kernel
theorem part_oom : scan (.fork initial deck) 15 f_oom 3 1354 1552 = true := by decide +kernel
theorem part_oooo : scan (.fork initial deck) 14 f_oooo 4 15554 15554 = true := by decide +kernel
theorem part_oooq : scan (.fork initial deck) 14 f_oooq 4 17554 15556 = true := by decide +kernel
theorem part_ooos : scan (.fork initial deck) 14 f_ooos 4 19554 15558 = true := by decide +kernel
theorem part_ooo : scan (.fork initial deck) 15 f_ooo 3 1554 1554 = true := by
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
    · exact part_oooo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oooq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooos

theorem part_oop : scan (.fork initial deck) 15 f_oop 3 1654 1555 = true := by decide +kernel
theorem part_ooq : scan (.fork initial deck) 15 f_ooq 3 1754 1556 = true := by decide +kernel
theorem part_oor : scan (.fork initial deck) 15 f_oor 3 1854 1557 = true := by decide +kernel
theorem part_oo : scan (.fork initial deck) 16 f_oo 2 154 154 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ooa
  · apply takeCell
    · decide +kernel
    · exact part_oob
  · apply takeCell
    · decide +kernel
    · exact part_ooc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oog
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooi
  · apply takeCell
    · decide +kernel
    · exact part_ooj
  · apply takeCell
    · decide +kernel
    · exact part_ook
  · apply takeCell
    · decide +kernel
    · exact part_ool
  · apply takeCell
    · decide +kernel
    · exact part_oom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ooo
  · apply takeCell
    · decide +kernel
    · exact part_oop
  · apply takeCell
    · decide +kernel
    · exact part_ooq
  · apply takeCell
    · decide +kernel
    · exact part_oor
  · decide +kernel

theorem part_oqa : scan (.fork initial deck) 15 f_oqa 3 174 1560 = true := by decide +kernel
theorem part_oqc : scan (.fork initial deck) 15 f_oqc 3 374 1562 = true := by decide +kernel
theorem part_oqe : scan (.fork initial deck) 15 f_oqe 3 574 1564 = true := by decide +kernel
theorem part_oqg : scan (.fork initial deck) 15 f_oqg 3 774 1566 = true := by decide +kernel
theorem part_oqig : scan (.fork initial deck) 14 f_oqig 4 6974 15686 = true := by decide +kernel
theorem part_oqii : scan (.fork initial deck) 14 f_oqii 4 8974 15688 = true := by decide +kernel
theorem part_oqik : scan (.fork initial deck) 14 f_oqik 4 10974 15690 = true := by decide +kernel
theorem part_oqim : scan (.fork initial deck) 14 f_oqim 4 12974 15692 = true := by decide +kernel
theorem part_oqi : scan (.fork initial deck) 15 f_oqi 3 974 1568 = true := by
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
    · exact part_oqig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqii
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqim
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_oqj : scan (.fork initial deck) 15 f_oqj 3 1074 1569 = true := by decide +kernel
theorem part_oqk : scan (.fork initial deck) 15 f_oqk 3 1174 1570 = true := by decide +kernel
theorem part_oqm : scan (.fork initial deck) 15 f_oqm 3 1374 1572 = true := by decide +kernel
theorem part_oqn : scan (.fork initial deck) 15 f_oqn 3 1474 1573 = true := by decide +kernel
theorem part_oqq : scan (.fork initial deck) 15 f_oqq 3 1774 1576 = true := by decide +kernel
theorem part_oqr : scan (.fork initial deck) 15 f_oqr 3 1874 1577 = true := by decide +kernel
theorem part_oqs : scan (.fork initial deck) 15 f_oqs 3 1974 1578 = true := by decide +kernel
theorem part_oq : scan (.fork initial deck) 16 f_oq 2 174 156 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oqa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqi
  · apply takeCell
    · decide +kernel
    · exact part_oqj
  · apply takeCell
    · decide +kernel
    · exact part_oqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqm
  · apply takeCell
    · decide +kernel
    · exact part_oqn
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oqq
  · apply takeCell
    · decide +kernel
    · exact part_oqr
  · apply takeCell
    · decide +kernel
    · exact part_oqs

theorem part_or : scan (.fork initial deck) 16 f_or 2 184 157 = true := by decide +kernel
theorem part_osa : scan (.fork initial deck) 15 f_osa 3 194 1580 = true := by decide +kernel
theorem part_osc : scan (.fork initial deck) 15 f_osc 3 394 1582 = true := by decide +kernel
theorem part_ose : scan (.fork initial deck) 15 f_ose 3 594 1584 = true := by decide +kernel
theorem part_osf : scan (.fork initial deck) 15 f_osf 3 694 1585 = true := by decide +kernel
theorem part_osge : scan (.fork initial deck) 14 f_osge 4 4794 15864 = true := by decide +kernel
theorem part_osgg : scan (.fork initial deck) 14 f_osgg 4 6794 15866 = true := by decide +kernel
theorem part_osgi : scan (.fork initial deck) 14 f_osgi 4 8794 15868 = true := by decide +kernel
theorem part_osgk : scan (.fork initial deck) 14 f_osgk 4 10794 15870 = true := by decide +kernel
theorem part_osgm : scan (.fork initial deck) 14 f_osgm 4 12794 15872 = true := by decide +kernel
theorem part_osgq : scan (.fork initial deck) 14 f_osgq 4 16794 15876 = true := by decide +kernel
theorem part_osgs : scan (.fork initial deck) 14 f_osgs 4 18794 15878 = true := by decide +kernel
theorem part_osg : scan (.fork initial deck) 15 f_osg 3 794 1586 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osge
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osgm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osgq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osgs

theorem part_osh : scan (.fork initial deck) 15 f_osh 3 894 1587 = true := by decide +kernel
theorem part_osi : scan (.fork initial deck) 15 f_osi 3 994 1588 = true := by decide +kernel
theorem part_osj : scan (.fork initial deck) 15 f_osj 3 1094 1589 = true := by decide +kernel
theorem part_oska : scan (.fork initial deck) 14 f_oska 4 1194 15900 = true := by decide +kernel
theorem part_oske : scan (.fork initial deck) 14 f_oske 4 5194 15904 = true := by decide +kernel
theorem part_oskm : scan (.fork initial deck) 14 f_oskm 4 13194 15912 = true := by decide +kernel
theorem part_osko : scan (.fork initial deck) 14 f_osko 4 15194 15914 = true := by decide +kernel
theorem part_oskq : scan (.fork initial deck) 14 f_oskq 4 17194 15916 = true := by decide +kernel
theorem part_oskr : scan (.fork initial deck) 14 f_oskr 4 18194 15917 = true := by decide +kernel
theorem part_osk : scan (.fork initial deck) 15 f_osk 3 1194 1590 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oska
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oske
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oskm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osko
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oskq
  · apply takeCell
    · decide +kernel
    · exact part_oskr
  · decide +kernel

theorem part_osl : scan (.fork initial deck) 15 f_osl 3 1294 1591 = true := by decide +kernel
theorem part_osm : scan (.fork initial deck) 15 f_osm 3 1394 1592 = true := by decide +kernel
theorem part_osn : scan (.fork initial deck) 15 f_osn 3 1494 1593 = true := by decide +kernel
theorem part_osoa : scan (.fork initial deck) 14 f_osoa 4 1594 15940 = true := by decide +kernel
theorem part_osoc : scan (.fork initial deck) 14 f_osoc 4 3594 15942 = true := by decide +kernel
theorem part_osoe : scan (.fork initial deck) 14 f_osoe 4 5594 15944 = true := by decide +kernel
theorem part_osoj : scan (.fork initial deck) 14 f_osoj 4 10594 15949 = true := by decide +kernel
theorem part_osok : scan (.fork initial deck) 14 f_osok 4 11594 15950 = true := by decide +kernel
theorem part_osom : scan (.fork initial deck) 14 f_osom 4 13594 15952 = true := by decide +kernel
theorem part_oson : scan (.fork initial deck) 14 f_oson 4 14594 15953 = true := by decide +kernel
theorem part_osoq : scan (.fork initial deck) 14 f_osoq 4 17594 15956 = true := by decide +kernel
theorem part_osos : scan (.fork initial deck) 14 f_osos 4 19594 15958 = true := by decide +kernel
theorem part_oso : scan (.fork initial deck) 15 f_oso 3 1594 1594 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_osoa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osoc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osoe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osoj
  · apply takeCell
    · decide +kernel
    · exact part_osok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osom
  · apply takeCell
    · decide +kernel
    · exact part_oson
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osoq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osos

theorem part_osp : scan (.fork initial deck) 15 f_osp 3 1694 1595 = true := by decide +kernel
theorem part_osq : scan (.fork initial deck) 15 f_osq 3 1794 1596 = true := by decide +kernel
theorem part_osr : scan (.fork initial deck) 15 f_osr 3 1894 1597 = true := by decide +kernel
theorem part_oss : scan (.fork initial deck) 15 f_oss 3 1994 1598 = true := by decide +kernel
theorem part_os : scan (.fork initial deck) 16 f_os 2 194 158 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_osa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_osc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ose
  · apply takeCell
    · decide +kernel
    · exact part_osf
  · apply takeCell
    · decide +kernel
    · exact part_osg
  · apply takeCell
    · decide +kernel
    · exact part_osh
  · apply takeCell
    · decide +kernel
    · exact part_osi
  · apply takeCell
    · decide +kernel
    · exact part_osj
  · apply takeCell
    · decide +kernel
    · exact part_osk
  · apply takeCell
    · decide +kernel
    · exact part_osl
  · apply takeCell
    · decide +kernel
    · exact part_osm
  · apply takeCell
    · decide +kernel
    · exact part_osn
  · apply takeCell
    · decide +kernel
    · exact part_oso
  · apply takeCell
    · decide +kernel
    · exact part_osp
  · apply takeCell
    · decide +kernel
    · exact part_osq
  · apply takeCell
    · decide +kernel
    · exact part_osr
  · apply takeCell
    · decide +kernel
    · exact part_oss

theorem part_o : scan (.fork initial deck) 17 f_o 1 14 14 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_oa
  · apply takeCell
    · decide +kernel
    · exact part_ob
  · apply takeCell
    · decide +kernel
    · exact part_oc
  · apply takeCell
    · decide +kernel
    · exact part_od
  · apply takeCell
    · decide +kernel
    · exact part_oe
  · apply takeCell
    · decide +kernel
    · exact part_of
  · apply takeCell
    · decide +kernel
    · exact part_og
  · apply takeCell
    · decide +kernel
    · exact part_oh
  · apply takeCell
    · decide +kernel
    · exact part_oi
  · apply takeCell
    · decide +kernel
    · exact part_oj
  · apply takeCell
    · decide +kernel
    · exact part_ok
  · apply takeCell
    · decide +kernel
    · exact part_ol
  · apply takeCell
    · decide +kernel
    · exact part_om
  · apply takeCell
    · decide +kernel
    · exact part_on
  · apply takeCell
    · decide +kernel
    · exact part_oo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_oq
  · apply takeCell
    · decide +kernel
    · exact part_or
  · apply takeCell
    · decide +kernel
    · exact part_os

end FourPhase.Prefix.Peaks
