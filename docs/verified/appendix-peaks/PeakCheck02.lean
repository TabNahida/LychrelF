import PeakTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Peaks
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000

theorem part_caaa : scan (.fork initial deck) 14 f_caaa 4 2 2000 = true := by decide +kernel
theorem part_caac : scan (.fork initial deck) 14 f_caac 4 2002 2002 = true := by decide +kernel
theorem part_caam : scan (.fork initial deck) 14 f_caam 4 12002 2012 = true := by decide +kernel
theorem part_caao : scan (.fork initial deck) 14 f_caao 4 14002 2014 = true := by decide +kernel
theorem part_caaq : scan (.fork initial deck) 14 f_caaq 4 16002 2016 = true := by decide +kernel
theorem part_caa : scan (.fork initial deck) 15 f_caa 3 2 200 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_caaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_caac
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
    · exact part_caam
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_caao
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_caaq
  · decide +kernel
  · decide +kernel

theorem part_cab : scan (.fork initial deck) 15 f_cab 3 102 201 = true := by decide +kernel
theorem part_cac : scan (.fork initial deck) 15 f_cac 3 202 202 = true := by decide +kernel
theorem part_caea : scan (.fork initial deck) 14 f_caea 4 402 2040 = true := by decide +kernel
theorem part_caeb : scan (.fork initial deck) 14 f_caeb 4 1402 2041 = true := by decide +kernel
theorem part_caec : scan (.fork initial deck) 14 f_caec 4 2402 2042 = true := by decide +kernel
theorem part_caee : scan (.fork initial deck) 14 f_caee 4 4402 2044 = true := by decide +kernel
theorem part_caeg : scan (.fork initial deck) 14 f_caeg 4 6402 2046 = true := by decide +kernel
theorem part_caek : scan (.fork initial deck) 14 f_caek 4 10402 2050 = true := by decide +kernel
theorem part_cae : scan (.fork initial deck) 15 f_cae 3 402 204 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_caea
  · apply takeCell
    · decide +kernel
    · exact part_caeb
  · apply takeCell
    · decide +kernel
    · exact part_caec
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_caee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_caeg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_caek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_caf : scan (.fork initial deck) 15 f_caf 3 502 205 = true := by decide +kernel
theorem part_caga : scan (.fork initial deck) 14 f_caga 4 602 2060 = true := by decide +kernel
theorem part_cagg : scan (.fork initial deck) 14 f_cagg 4 6602 2066 = true := by decide +kernel
theorem part_cag : scan (.fork initial deck) 15 f_cag 3 602 206 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_caga
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cagg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cai : scan (.fork initial deck) 15 f_cai 3 802 208 = true := by decide +kernel
theorem part_cak : scan (.fork initial deck) 15 f_cak 3 1002 210 = true := by decide +kernel
theorem part_cam : scan (.fork initial deck) 15 f_cam 3 1202 212 = true := by decide +kernel
theorem part_ca : scan (.fork initial deck) 16 f_ca 2 2 20 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_caa
  · apply takeCell
    · decide +kernel
    · exact part_cab
  · apply takeCell
    · decide +kernel
    · exact part_cac
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cae
  · apply takeCell
    · decide +kernel
    · exact part_caf
  · apply takeCell
    · decide +kernel
    · exact part_cag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cak
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cam
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cbab : scan (.fork initial deck) 14 f_cbab 4 1012 2101 = true := by decide +kernel
theorem part_cbad : scan (.fork initial deck) 14 f_cbad 4 3012 2103 = true := by decide +kernel
theorem part_cbae : scan (.fork initial deck) 14 f_cbae 4 4012 2104 = true := by decide +kernel
theorem part_cbaf : scan (.fork initial deck) 14 f_cbaf 4 5012 2105 = true := by decide +kernel
theorem part_cbag : scan (.fork initial deck) 14 f_cbag 4 6012 2106 = true := by decide +kernel
theorem part_cbak : scan (.fork initial deck) 14 f_cbak 4 10012 2110 = true := by decide +kernel
theorem part_cbaq : scan (.fork initial deck) 14 f_cbaq 4 16012 2116 = true := by decide +kernel
theorem part_cba : scan (.fork initial deck) 15 f_cba 3 12 210 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbab
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbad
  · apply takeCell
    · decide +kernel
    · exact part_cbae
  · apply takeCell
    · decide +kernel
    · exact part_cbaf
  · apply takeCell
    · decide +kernel
    · exact part_cbag
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbaq
  · decide +kernel
  · decide +kernel

theorem part_cbba : scan (.fork initial deck) 14 f_cbba 4 112 2110 = true := by decide +kernel
theorem part_cbbb : scan (.fork initial deck) 14 f_cbbb 4 1112 2111 = true := by decide +kernel
theorem part_cbbc : scan (.fork initial deck) 14 f_cbbc 4 2112 2112 = true := by decide +kernel
theorem part_cbb : scan (.fork initial deck) 15 f_cbb 3 112 211 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cbba
  · apply takeCell
    · decide +kernel
    · exact part_cbbb
  · apply takeCell
    · decide +kernel
    · exact part_cbbc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cbc : scan (.fork initial deck) 15 f_cbc 3 212 212 = true := by decide +kernel
theorem part_cbd : scan (.fork initial deck) 15 f_cbd 3 312 213 = true := by decide +kernel
theorem part_cbe : scan (.fork initial deck) 15 f_cbe 3 412 214 = true := by decide +kernel
theorem part_cbf : scan (.fork initial deck) 15 f_cbf 3 512 215 = true := by decide +kernel
theorem part_cbg : scan (.fork initial deck) 15 f_cbg 3 612 216 = true := by decide +kernel
theorem part_cbh : scan (.fork initial deck) 15 f_cbh 3 712 217 = true := by decide +kernel
theorem part_cbi : scan (.fork initial deck) 15 f_cbi 3 812 218 = true := by decide +kernel
theorem part_cbja : scan (.fork initial deck) 14 f_cbja 4 912 2190 = true := by decide +kernel
theorem part_cbjb : scan (.fork initial deck) 14 f_cbjb 4 1912 2191 = true := by decide +kernel
theorem part_cbjc : scan (.fork initial deck) 14 f_cbjc 4 2912 2192 = true := by decide +kernel
theorem part_cbje : scan (.fork initial deck) 14 f_cbje 4 4912 2194 = true := by decide +kernel
theorem part_cbjf : scan (.fork initial deck) 14 f_cbjf 4 5912 2195 = true := by decide +kernel
theorem part_cbjg : scan (.fork initial deck) 14 f_cbjg 4 6912 2196 = true := by decide +kernel
theorem part_cbji : scan (.fork initial deck) 14 f_cbji 4 8912 2198 = true := by decide +kernel
theorem part_cbjj : scan (.fork initial deck) 14 f_cbjj 4 9912 2199 = true := by decide +kernel
theorem part_cbjk : scan (.fork initial deck) 14 f_cbjk 4 10912 2200 = true := by decide +kernel
theorem part_cbjl : scan (.fork initial deck) 14 f_cbjl 4 11912 2201 = true := by decide +kernel
theorem part_cbjm : scan (.fork initial deck) 14 f_cbjm 4 12912 2202 = true := by decide +kernel
theorem part_cbjn : scan (.fork initial deck) 14 f_cbjn 4 13912 2203 = true := by decide +kernel
theorem part_cbjr : scan (.fork initial deck) 14 f_cbjr 4 17912 2207 = true := by decide +kernel
theorem part_cbj : scan (.fork initial deck) 15 f_cbj 3 912 219 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cbja
  · apply takeCell
    · decide +kernel
    · exact part_cbjb
  · apply takeCell
    · decide +kernel
    · exact part_cbjc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbje
  · apply takeCell
    · decide +kernel
    · exact part_cbjf
  · apply takeCell
    · decide +kernel
    · exact part_cbjg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbji
  · apply takeCell
    · decide +kernel
    · exact part_cbjj
  · apply takeCell
    · decide +kernel
    · exact part_cbjk
  · apply takeCell
    · decide +kernel
    · exact part_cbjl
  · apply takeCell
    · decide +kernel
    · exact part_cbjm
  · apply takeCell
    · decide +kernel
    · exact part_cbjn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbjr
  · decide +kernel

theorem part_cbka : scan (.fork initial deck) 14 f_cbka 4 1012 2200 = true := by decide +kernel
theorem part_cbke : scan (.fork initial deck) 14 f_cbke 4 5012 2204 = true := by decide +kernel
theorem part_cbkf : scan (.fork initial deck) 14 f_cbkf 4 6012 2205 = true := by decide +kernel
theorem part_cbkg : scan (.fork initial deck) 14 f_cbkg 4 7012 2206 = true := by decide +kernel
theorem part_cbkj : scan (.fork initial deck) 14 f_cbkj 4 10012 2209 = true := by decide +kernel
theorem part_cbk : scan (.fork initial deck) 15 f_cbk 3 1012 220 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cbka
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbke
  · apply takeCell
    · decide +kernel
    · exact part_cbkf
  · apply takeCell
    · decide +kernel
    · exact part_cbkg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbkj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cblc : scan (.fork initial deck) 14 f_cblc 4 3112 2212 = true := by decide +kernel
theorem part_cbld : scan (.fork initial deck) 14 f_cbld 4 4112 2213 = true := by decide +kernel
theorem part_cble : scan (.fork initial deck) 14 f_cble 4 5112 2214 = true := by decide +kernel
theorem part_cblg : scan (.fork initial deck) 14 f_cblg 4 7112 2216 = true := by decide +kernel
theorem part_cblk : scan (.fork initial deck) 14 f_cblk 4 11112 2220 = true := by decide +kernel
theorem part_cbll : scan (.fork initial deck) 14 f_cbll 4 12112 2221 = true := by decide +kernel
theorem part_cbl : scan (.fork initial deck) 15 f_cbl 3 1112 221 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cblc
  · apply takeCell
    · decide +kernel
    · exact part_cbld
  · apply takeCell
    · decide +kernel
    · exact part_cble
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cblg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cblk
  · apply takeCell
    · decide +kernel
    · exact part_cbll
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cbm : scan (.fork initial deck) 15 f_cbm 3 1212 222 = true := by decide +kernel
theorem part_cbnd : scan (.fork initial deck) 14 f_cbnd 4 4312 2233 = true := by decide +kernel
theorem part_cbne : scan (.fork initial deck) 14 f_cbne 4 5312 2234 = true := by decide +kernel
theorem part_cbnf : scan (.fork initial deck) 14 f_cbnf 4 6312 2235 = true := by decide +kernel
theorem part_cbng : scan (.fork initial deck) 14 f_cbng 4 7312 2236 = true := by decide +kernel
theorem part_cbnh : scan (.fork initial deck) 14 f_cbnh 4 8312 2237 = true := by decide +kernel
theorem part_cbni : scan (.fork initial deck) 14 f_cbni 4 9312 2238 = true := by decide +kernel
theorem part_cbnj : scan (.fork initial deck) 14 f_cbnj 4 10312 2239 = true := by decide +kernel
theorem part_cbnk : scan (.fork initial deck) 14 f_cbnk 4 11312 2240 = true := by decide +kernel
theorem part_cbn : scan (.fork initial deck) 15 f_cbn 3 1312 223 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbnd
  · apply takeCell
    · decide +kernel
    · exact part_cbne
  · apply takeCell
    · decide +kernel
    · exact part_cbnf
  · apply takeCell
    · decide +kernel
    · exact part_cbng
  · apply takeCell
    · decide +kernel
    · exact part_cbnh
  · apply takeCell
    · decide +kernel
    · exact part_cbni
  · apply takeCell
    · decide +kernel
    · exact part_cbnj
  · apply takeCell
    · decide +kernel
    · exact part_cbnk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cbof : scan (.fork initial deck) 14 f_cbof 4 6412 2245 = true := by decide +kernel
theorem part_cbog : scan (.fork initial deck) 14 f_cbog 4 7412 2246 = true := by decide +kernel
theorem part_cbok : scan (.fork initial deck) 14 f_cbok 4 11412 2250 = true := by decide +kernel
theorem part_cbol : scan (.fork initial deck) 14 f_cbol 4 12412 2251 = true := by decide +kernel
theorem part_cbo : scan (.fork initial deck) 15 f_cbo 3 1412 224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbof
  · apply takeCell
    · decide +kernel
    · exact part_cbog
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cbok
  · apply takeCell
    · decide +kernel
    · exact part_cbol
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cbp : scan (.fork initial deck) 15 f_cbp 3 1512 225 = true := by decide +kernel
theorem part_cbq : scan (.fork initial deck) 15 f_cbq 3 1612 226 = true := by decide +kernel
theorem part_cbr : scan (.fork initial deck) 15 f_cbr 3 1712 227 = true := by decide +kernel
theorem part_cbs : scan (.fork initial deck) 15 f_cbs 3 1812 228 = true := by decide +kernel
theorem part_cb : scan (.fork initial deck) 16 f_cb 2 12 21 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cba
  · apply takeCell
    · decide +kernel
    · exact part_cbb
  · apply takeCell
    · decide +kernel
    · exact part_cbc
  · apply takeCell
    · decide +kernel
    · exact part_cbd
  · apply takeCell
    · decide +kernel
    · exact part_cbe
  · apply takeCell
    · decide +kernel
    · exact part_cbf
  · apply takeCell
    · decide +kernel
    · exact part_cbg
  · apply takeCell
    · decide +kernel
    · exact part_cbh
  · apply takeCell
    · decide +kernel
    · exact part_cbi
  · apply takeCell
    · decide +kernel
    · exact part_cbj
  · apply takeCell
    · decide +kernel
    · exact part_cbk
  · apply takeCell
    · decide +kernel
    · exact part_cbl
  · apply takeCell
    · decide +kernel
    · exact part_cbm
  · apply takeCell
    · decide +kernel
    · exact part_cbn
  · apply takeCell
    · decide +kernel
    · exact part_cbo
  · apply takeCell
    · decide +kernel
    · exact part_cbp
  · apply takeCell
    · decide +kernel
    · exact part_cbq
  · apply takeCell
    · decide +kernel
    · exact part_cbr
  · apply takeCell
    · decide +kernel
    · exact part_cbs

theorem part_ccaa : scan (.fork initial deck) 14 f_ccaa 4 22 2200 = true := by decide +kernel
theorem part_ccab : scan (.fork initial deck) 14 f_ccab 4 1022 2201 = true := by decide +kernel
theorem part_ccac : scan (.fork initial deck) 14 f_ccac 4 2022 2202 = true := by decide +kernel
theorem part_ccad : scan (.fork initial deck) 14 f_ccad 4 3022 2203 = true := by decide +kernel
theorem part_ccae : scan (.fork initial deck) 14 f_ccae 4 4022 2204 = true := by decide +kernel
theorem part_ccaf : scan (.fork initial deck) 14 f_ccaf 4 5022 2205 = true := by decide +kernel
theorem part_ccag : scan (.fork initial deck) 14 f_ccag 4 6022 2206 = true := by decide +kernel
theorem part_ccah : scan (.fork initial deck) 14 f_ccah 4 7022 2207 = true := by decide +kernel
theorem part_ccai : scan (.fork initial deck) 14 f_ccai 4 8022 2208 = true := by decide +kernel
theorem part_ccao : scan (.fork initial deck) 14 f_ccao 4 14022 2214 = true := by decide +kernel
theorem part_cca : scan (.fork initial deck) 15 f_cca 3 22 220 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ccaa
  · apply takeCell
    · decide +kernel
    · exact part_ccab
  · apply takeCell
    · decide +kernel
    · exact part_ccac
  · apply takeCell
    · decide +kernel
    · exact part_ccad
  · apply takeCell
    · decide +kernel
    · exact part_ccae
  · apply takeCell
    · decide +kernel
    · exact part_ccaf
  · apply takeCell
    · decide +kernel
    · exact part_ccag
  · apply takeCell
    · decide +kernel
    · exact part_ccah
  · apply takeCell
    · decide +kernel
    · exact part_ccai
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ccba : scan (.fork initial deck) 14 f_ccba 4 122 2210 = true := by decide +kernel
theorem part_ccbb : scan (.fork initial deck) 14 f_ccbb 4 1122 2211 = true := by decide +kernel
theorem part_ccbc : scan (.fork initial deck) 14 f_ccbc 4 2122 2212 = true := by decide +kernel
theorem part_ccbf : scan (.fork initial deck) 14 f_ccbf 4 5122 2215 = true := by decide +kernel
theorem part_ccbg : scan (.fork initial deck) 14 f_ccbg 4 6122 2216 = true := by decide +kernel
theorem part_ccb : scan (.fork initial deck) 15 f_ccb 3 122 221 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ccba
  · apply takeCell
    · decide +kernel
    · exact part_ccbb
  · apply takeCell
    · decide +kernel
    · exact part_ccbc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccbf
  · apply takeCell
    · decide +kernel
    · exact part_ccbg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cccb : scan (.fork initial deck) 14 f_cccb 4 1222 2221 = true := by decide +kernel
theorem part_cccca : scan (.fork initial deck) 13 f_cccca 5 2222 22220 = true := by decide +kernel
theorem part_ccccc : scan (.fork initial deck) 13 f_ccccc 5 22222 22222 = true := by decide +kernel
theorem part_ccccf : scan (.fork initial deck) 13 f_ccccf 5 52222 22225 = true := by decide +kernel
theorem part_ccccg : scan (.fork initial deck) 13 f_ccccg 5 62222 22226 = true := by decide +kernel
theorem part_cccc : scan (.fork initial deck) 14 f_cccc 4 2222 2222 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cccca
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccccc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccccf
  · apply takeCell
    · decide +kernel
    · exact part_ccccg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cccd : scan (.fork initial deck) 14 f_cccd 4 3222 2223 = true := by decide +kernel
theorem part_cccec : scan (.fork initial deck) 13 f_cccec 5 24222 22242 = true := by decide +kernel
theorem part_ccced : scan (.fork initial deck) 13 f_ccced 5 34222 22243 = true := by decide +kernel
theorem part_cccee : scan (.fork initial deck) 13 f_cccee 5 44222 22244 = true := by decide +kernel
theorem part_ccceh : scan (.fork initial deck) 13 f_ccceh 5 74222 22247 = true := by decide +kernel
theorem part_ccces : scan (.fork initial deck) 13 f_ccces 5 184222 22258 = true := by decide +kernel
theorem part_ccce : scan (.fork initial deck) 14 f_ccce 4 4222 2224 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cccec
  · apply takeCell
    · decide +kernel
    · exact part_ccced
  · apply takeCell
    · decide +kernel
    · exact part_cccee
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccceh
  · decide +kernel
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
    · exact part_ccces

theorem part_cccf : scan (.fork initial deck) 14 f_cccf 4 5222 2225 = true := by decide +kernel
theorem part_cccg : scan (.fork initial deck) 14 f_cccg 4 6222 2226 = true := by decide +kernel
theorem part_ccch : scan (.fork initial deck) 14 f_ccch 4 7222 2227 = true := by decide +kernel
theorem part_ccci : scan (.fork initial deck) 14 f_ccci 4 8222 2228 = true := by decide +kernel
theorem part_cccj : scan (.fork initial deck) 14 f_cccj 4 9222 2229 = true := by decide +kernel
theorem part_ccck : scan (.fork initial deck) 14 f_ccck 4 10222 2230 = true := by decide +kernel
theorem part_ccco : scan (.fork initial deck) 14 f_ccco 4 14222 2234 = true := by decide +kernel
theorem part_cccq : scan (.fork initial deck) 14 f_cccq 4 16222 2236 = true := by decide +kernel
theorem part_ccc : scan (.fork initial deck) 15 f_ccc 3 222 222 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cccb
  · apply takeCell
    · decide +kernel
    · exact part_cccc
  · apply takeCell
    · decide +kernel
    · exact part_cccd
  · apply takeCell
    · decide +kernel
    · exact part_ccce
  · apply takeCell
    · decide +kernel
    · exact part_cccf
  · apply takeCell
    · decide +kernel
    · exact part_cccg
  · apply takeCell
    · decide +kernel
    · exact part_ccch
  · apply takeCell
    · decide +kernel
    · exact part_ccci
  · apply takeCell
    · decide +kernel
    · exact part_cccj
  · apply takeCell
    · decide +kernel
    · exact part_ccck
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccco
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cccq
  · decide +kernel
  · decide +kernel

theorem part_ccda : scan (.fork initial deck) 14 f_ccda 4 322 2230 = true := by decide +kernel
theorem part_ccdb : scan (.fork initial deck) 14 f_ccdb 4 1322 2231 = true := by decide +kernel
theorem part_ccdd : scan (.fork initial deck) 14 f_ccdd 4 3322 2233 = true := by decide +kernel
theorem part_ccde : scan (.fork initial deck) 14 f_ccde 4 4322 2234 = true := by decide +kernel
theorem part_ccdf : scan (.fork initial deck) 14 f_ccdf 4 5322 2235 = true := by decide +kernel
theorem part_ccdg : scan (.fork initial deck) 14 f_ccdg 4 6322 2236 = true := by decide +kernel
theorem part_ccdh : scan (.fork initial deck) 14 f_ccdh 4 7322 2237 = true := by decide +kernel
theorem part_ccdj : scan (.fork initial deck) 14 f_ccdj 4 9322 2239 = true := by decide +kernel
theorem part_ccdk : scan (.fork initial deck) 14 f_ccdk 4 10322 2240 = true := by decide +kernel
theorem part_ccdl : scan (.fork initial deck) 14 f_ccdl 4 11322 2241 = true := by decide +kernel
theorem part_ccd : scan (.fork initial deck) 15 f_ccd 3 322 223 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ccda
  · apply takeCell
    · decide +kernel
    · exact part_ccdb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccdd
  · apply takeCell
    · decide +kernel
    · exact part_ccde
  · apply takeCell
    · decide +kernel
    · exact part_ccdf
  · apply takeCell
    · decide +kernel
    · exact part_ccdg
  · apply takeCell
    · decide +kernel
    · exact part_ccdh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccdj
  · apply takeCell
    · decide +kernel
    · exact part_ccdk
  · apply takeCell
    · decide +kernel
    · exact part_ccdl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ccea : scan (.fork initial deck) 14 f_ccea 4 422 2240 = true := by decide +kernel
theorem part_ccec : scan (.fork initial deck) 14 f_ccec 4 2422 2242 = true := by decide +kernel
theorem part_cced : scan (.fork initial deck) 14 f_cced 4 3422 2243 = true := by decide +kernel
theorem part_ccee : scan (.fork initial deck) 14 f_ccee 4 4422 2244 = true := by decide +kernel
theorem part_cceg : scan (.fork initial deck) 14 f_cceg 4 6422 2246 = true := by decide +kernel
theorem part_cceh : scan (.fork initial deck) 14 f_cceh 4 7422 2247 = true := by decide +kernel
theorem part_cceie : scan (.fork initial deck) 13 f_cceie 5 48422 22484 = true := by decide +kernel
theorem part_cceig : scan (.fork initial deck) 13 f_cceig 5 68422 22486 = true := by decide +kernel
theorem part_cceii : scan (.fork initial deck) 13 f_cceii 5 88422 22488 = true := by decide +kernel
theorem part_cceij : scan (.fork initial deck) 13 f_cceij 5 98422 22489 = true := by decide +kernel
theorem part_cceik : scan (.fork initial deck) 13 f_cceik 5 108422 22490 = true := by decide +kernel
theorem part_ccei : scan (.fork initial deck) 14 f_ccei 4 8422 2248 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cceie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cceig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cceii
  · apply takeCell
    · decide +kernel
    · exact part_cceij
  · apply takeCell
    · decide +kernel
    · exact part_cceik
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ccej : scan (.fork initial deck) 14 f_ccej 4 9422 2249 = true := by decide +kernel
theorem part_ccek : scan (.fork initial deck) 14 f_ccek 4 10422 2250 = true := by decide +kernel
theorem part_ccel : scan (.fork initial deck) 14 f_ccel 4 11422 2251 = true := by decide +kernel
theorem part_ccem : scan (.fork initial deck) 14 f_ccem 4 12422 2252 = true := by decide +kernel
theorem part_ccen : scan (.fork initial deck) 14 f_ccen 4 13422 2253 = true := by decide +kernel
theorem part_cceo : scan (.fork initial deck) 14 f_cceo 4 14422 2254 = true := by decide +kernel
theorem part_ccep : scan (.fork initial deck) 14 f_ccep 4 15422 2255 = true := by decide +kernel
theorem part_cceq : scan (.fork initial deck) 14 f_cceq 4 16422 2256 = true := by decide +kernel
theorem part_cces : scan (.fork initial deck) 14 f_cces 4 18422 2258 = true := by decide +kernel
theorem part_cce : scan (.fork initial deck) 15 f_cce 3 422 224 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ccea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccec
  · apply takeCell
    · decide +kernel
    · exact part_cced
  · apply takeCell
    · decide +kernel
    · exact part_ccee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cceg
  · apply takeCell
    · decide +kernel
    · exact part_cceh
  · apply takeCell
    · decide +kernel
    · exact part_ccei
  · apply takeCell
    · decide +kernel
    · exact part_ccej
  · apply takeCell
    · decide +kernel
    · exact part_ccek
  · apply takeCell
    · decide +kernel
    · exact part_ccel
  · apply takeCell
    · decide +kernel
    · exact part_ccem
  · apply takeCell
    · decide +kernel
    · exact part_ccen
  · apply takeCell
    · decide +kernel
    · exact part_cceo
  · apply takeCell
    · decide +kernel
    · exact part_ccep
  · apply takeCell
    · decide +kernel
    · exact part_cceq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cces

theorem part_ccfa : scan (.fork initial deck) 14 f_ccfa 4 522 2250 = true := by decide +kernel
theorem part_ccfb : scan (.fork initial deck) 14 f_ccfb 4 1522 2251 = true := by decide +kernel
theorem part_ccfg : scan (.fork initial deck) 14 f_ccfg 4 6522 2256 = true := by decide +kernel
theorem part_ccfh : scan (.fork initial deck) 14 f_ccfh 4 7522 2257 = true := by decide +kernel
theorem part_ccfj : scan (.fork initial deck) 14 f_ccfj 4 9522 2259 = true := by decide +kernel
theorem part_ccfk : scan (.fork initial deck) 14 f_ccfk 4 10522 2260 = true := by decide +kernel
theorem part_ccf : scan (.fork initial deck) 15 f_ccf 3 522 225 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ccfa
  · apply takeCell
    · decide +kernel
    · exact part_ccfb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccfg
  · apply takeCell
    · decide +kernel
    · exact part_ccfh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccfj
  · apply takeCell
    · decide +kernel
    · exact part_ccfk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ccgc : scan (.fork initial deck) 14 f_ccgc 4 2622 2262 = true := by decide +kernel
theorem part_ccgf : scan (.fork initial deck) 14 f_ccgf 4 5622 2265 = true := by decide +kernel
theorem part_ccgg : scan (.fork initial deck) 14 f_ccgg 4 6622 2266 = true := by decide +kernel
theorem part_ccgi : scan (.fork initial deck) 14 f_ccgi 4 8622 2268 = true := by decide +kernel
theorem part_ccgk : scan (.fork initial deck) 14 f_ccgk 4 10622 2270 = true := by decide +kernel
theorem part_ccgm : scan (.fork initial deck) 14 f_ccgm 4 12622 2272 = true := by decide +kernel
theorem part_ccgo : scan (.fork initial deck) 14 f_ccgo 4 14622 2274 = true := by decide +kernel
theorem part_ccgp : scan (.fork initial deck) 14 f_ccgp 4 15622 2275 = true := by decide +kernel
theorem part_ccgq : scan (.fork initial deck) 14 f_ccgq 4 16622 2276 = true := by decide +kernel
theorem part_ccg : scan (.fork initial deck) 15 f_ccg 3 622 226 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccgc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccgf
  · apply takeCell
    · decide +kernel
    · exact part_ccgg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccgi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccgk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccgm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccgo
  · apply takeCell
    · decide +kernel
    · exact part_ccgp
  · apply takeCell
    · decide +kernel
    · exact part_ccgq
  · decide +kernel
  · decide +kernel

theorem part_cchb : scan (.fork initial deck) 14 f_cchb 4 1722 2271 = true := by decide +kernel
theorem part_cchd : scan (.fork initial deck) 14 f_cchd 4 3722 2273 = true := by decide +kernel
theorem part_cchg : scan (.fork initial deck) 14 f_cchg 4 6722 2276 = true := by decide +kernel
theorem part_cchi : scan (.fork initial deck) 14 f_cchi 4 8722 2278 = true := by decide +kernel
theorem part_cchj : scan (.fork initial deck) 14 f_cchj 4 9722 2279 = true := by decide +kernel
theorem part_cch : scan (.fork initial deck) 15 f_cch 3 722 227 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cchb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cchd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cchg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cchi
  · apply takeCell
    · decide +kernel
    · exact part_cchj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ccii : scan (.fork initial deck) 14 f_ccii 4 8822 2288 = true := by decide +kernel
theorem part_ccij : scan (.fork initial deck) 14 f_ccij 4 9822 2289 = true := by decide +kernel
theorem part_ccik : scan (.fork initial deck) 14 f_ccik 4 10822 2290 = true := by decide +kernel
theorem part_ccil : scan (.fork initial deck) 14 f_ccil 4 11822 2291 = true := by decide +kernel
theorem part_cciq : scan (.fork initial deck) 14 f_cciq 4 16822 2296 = true := by decide +kernel
theorem part_ccir : scan (.fork initial deck) 14 f_ccir 4 17822 2297 = true := by decide +kernel
theorem part_cci : scan (.fork initial deck) 15 f_cci 3 822 228 = true := by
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
    · exact part_ccii
  · apply takeCell
    · decide +kernel
    · exact part_ccij
  · apply takeCell
    · decide +kernel
    · exact part_ccik
  · apply takeCell
    · decide +kernel
    · exact part_ccil
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cciq
  · apply takeCell
    · decide +kernel
    · exact part_ccir
  · decide +kernel

theorem part_ccjh : scan (.fork initial deck) 14 f_ccjh 4 7922 2297 = true := by decide +kernel
theorem part_ccji : scan (.fork initial deck) 14 f_ccji 4 8922 2298 = true := by decide +kernel
theorem part_ccjj : scan (.fork initial deck) 14 f_ccjj 4 9922 2299 = true := by decide +kernel
theorem part_ccjo : scan (.fork initial deck) 14 f_ccjo 4 14922 2304 = true := by decide +kernel
theorem part_ccj : scan (.fork initial deck) 15 f_ccj 3 922 229 = true := by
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
    · exact part_ccjh
  · apply takeCell
    · decide +kernel
    · exact part_ccji
  · apply takeCell
    · decide +kernel
    · exact part_ccjj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cckb : scan (.fork initial deck) 14 f_cckb 4 2022 2301 = true := by decide +kernel
theorem part_cckd : scan (.fork initial deck) 14 f_cckd 4 4022 2303 = true := by decide +kernel
theorem part_cckm : scan (.fork initial deck) 14 f_cckm 4 13022 2312 = true := by decide +kernel
theorem part_ccko : scan (.fork initial deck) 14 f_ccko 4 15022 2314 = true := by decide +kernel
theorem part_cck : scan (.fork initial deck) 15 f_cck 3 1022 230 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cckb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cckd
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
    · exact part_cckm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ccko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ccl : scan (.fork initial deck) 15 f_ccl 3 1122 231 = true := by decide +kernel
theorem part_ccm : scan (.fork initial deck) 15 f_ccm 3 1222 232 = true := by decide +kernel
theorem part_ccn : scan (.fork initial deck) 15 f_ccn 3 1322 233 = true := by decide +kernel
theorem part_cco : scan (.fork initial deck) 15 f_cco 3 1422 234 = true := by decide +kernel
theorem part_ccp : scan (.fork initial deck) 15 f_ccp 3 1522 235 = true := by decide +kernel
theorem part_ccq : scan (.fork initial deck) 15 f_ccq 3 1622 236 = true := by decide +kernel
theorem part_ccr : scan (.fork initial deck) 15 f_ccr 3 1722 237 = true := by decide +kernel
theorem part_cc : scan (.fork initial deck) 16 f_cc 2 22 22 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cca
  · apply takeCell
    · decide +kernel
    · exact part_ccb
  · apply takeCell
    · decide +kernel
    · exact part_ccc
  · apply takeCell
    · decide +kernel
    · exact part_ccd
  · apply takeCell
    · decide +kernel
    · exact part_cce
  · apply takeCell
    · decide +kernel
    · exact part_ccf
  · apply takeCell
    · decide +kernel
    · exact part_ccg
  · apply takeCell
    · decide +kernel
    · exact part_cch
  · apply takeCell
    · decide +kernel
    · exact part_cci
  · apply takeCell
    · decide +kernel
    · exact part_ccj
  · apply takeCell
    · decide +kernel
    · exact part_cck
  · apply takeCell
    · decide +kernel
    · exact part_ccl
  · apply takeCell
    · decide +kernel
    · exact part_ccm
  · apply takeCell
    · decide +kernel
    · exact part_ccn
  · apply takeCell
    · decide +kernel
    · exact part_cco
  · apply takeCell
    · decide +kernel
    · exact part_ccp
  · apply takeCell
    · decide +kernel
    · exact part_ccq
  · apply takeCell
    · decide +kernel
    · exact part_ccr
  · decide +kernel

theorem part_cda : scan (.fork initial deck) 15 f_cda 3 32 230 = true := by decide +kernel
theorem part_cdb : scan (.fork initial deck) 15 f_cdb 3 132 231 = true := by decide +kernel
theorem part_cdc : scan (.fork initial deck) 15 f_cdc 3 232 232 = true := by decide +kernel
theorem part_cddc : scan (.fork initial deck) 14 f_cddc 4 2332 2332 = true := by decide +kernel
theorem part_cddd : scan (.fork initial deck) 14 f_cddd 4 3332 2333 = true := by decide +kernel
theorem part_cdde : scan (.fork initial deck) 14 f_cdde 4 4332 2334 = true := by decide +kernel
theorem part_cddh : scan (.fork initial deck) 14 f_cddh 4 7332 2337 = true := by decide +kernel
theorem part_cdd : scan (.fork initial deck) 15 f_cdd 3 332 233 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cddc
  · apply takeCell
    · decide +kernel
    · exact part_cddd
  · apply takeCell
    · decide +kernel
    · exact part_cdde
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cddh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cde : scan (.fork initial deck) 15 f_cde 3 432 234 = true := by decide +kernel
theorem part_cdf : scan (.fork initial deck) 15 f_cdf 3 532 235 = true := by decide +kernel
theorem part_cdh : scan (.fork initial deck) 15 f_cdh 3 732 237 = true := by decide +kernel
theorem part_cdi : scan (.fork initial deck) 15 f_cdi 3 832 238 = true := by decide +kernel
theorem part_cdj : scan (.fork initial deck) 15 f_cdj 3 932 239 = true := by decide +kernel
theorem part_cd : scan (.fork initial deck) 16 f_cd 2 32 23 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cda
  · apply takeCell
    · decide +kernel
    · exact part_cdb
  · apply takeCell
    · decide +kernel
    · exact part_cdc
  · apply takeCell
    · decide +kernel
    · exact part_cdd
  · apply takeCell
    · decide +kernel
    · exact part_cde
  · apply takeCell
    · decide +kernel
    · exact part_cdf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cdh
  · apply takeCell
    · decide +kernel
    · exact part_cdi
  · apply takeCell
    · decide +kernel
    · exact part_cdj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cea : scan (.fork initial deck) 15 f_cea 3 42 240 = true := by decide +kernel
theorem part_cec : scan (.fork initial deck) 15 f_cec 3 242 242 = true := by decide +kernel
theorem part_ced : scan (.fork initial deck) 15 f_ced 3 342 243 = true := by decide +kernel
theorem part_cee : scan (.fork initial deck) 15 f_cee 3 442 244 = true := by decide +kernel
theorem part_cef : scan (.fork initial deck) 15 f_cef 3 542 245 = true := by decide +kernel
theorem part_cege : scan (.fork initial deck) 14 f_cege 4 4642 2464 = true := by decide +kernel
theorem part_cegg : scan (.fork initial deck) 14 f_cegg 4 6642 2466 = true := by decide +kernel
theorem part_cegh : scan (.fork initial deck) 14 f_cegh 4 7642 2467 = true := by decide +kernel
theorem part_cegi : scan (.fork initial deck) 14 f_cegi 4 8642 2468 = true := by decide +kernel
theorem part_cegj : scan (.fork initial deck) 14 f_cegj 4 9642 2469 = true := by decide +kernel
theorem part_cegm : scan (.fork initial deck) 14 f_cegm 4 12642 2472 = true := by decide +kernel
theorem part_cegs : scan (.fork initial deck) 14 f_cegs 4 18642 2478 = true := by decide +kernel
theorem part_ceg : scan (.fork initial deck) 15 f_ceg 3 642 246 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cege
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cegg
  · apply takeCell
    · decide +kernel
    · exact part_cegh
  · apply takeCell
    · decide +kernel
    · exact part_cegi
  · apply takeCell
    · decide +kernel
    · exact part_cegj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cegm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cegs

theorem part_ceh : scan (.fork initial deck) 15 f_ceh 3 742 247 = true := by decide +kernel
theorem part_cei : scan (.fork initial deck) 15 f_cei 3 842 248 = true := by decide +kernel
theorem part_cejb : scan (.fork initial deck) 14 f_cejb 4 1942 2491 = true := by decide +kernel
theorem part_cejg : scan (.fork initial deck) 14 f_cejg 4 6942 2496 = true := by decide +kernel
theorem part_cejj : scan (.fork initial deck) 14 f_cejj 4 9942 2499 = true := by decide +kernel
theorem part_cejo : scan (.fork initial deck) 14 f_cejo 4 14942 2504 = true := by decide +kernel
theorem part_cej : scan (.fork initial deck) 15 f_cej 3 942 249 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cejb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cejg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cejj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cejo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ceki : scan (.fork initial deck) 14 f_ceki 4 9042 2508 = true := by decide +kernel
theorem part_cekj : scan (.fork initial deck) 14 f_cekj 4 10042 2509 = true := by decide +kernel
theorem part_cekk : scan (.fork initial deck) 14 f_cekk 4 11042 2510 = true := by decide +kernel
theorem part_cekl : scan (.fork initial deck) 14 f_cekl 4 12042 2511 = true := by decide +kernel
theorem part_cekm : scan (.fork initial deck) 14 f_cekm 4 13042 2512 = true := by decide +kernel
theorem part_ceko : scan (.fork initial deck) 14 f_ceko 4 15042 2514 = true := by decide +kernel
theorem part_cek : scan (.fork initial deck) 15 f_cek 3 1042 250 = true := by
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
    · exact part_ceki
  · apply takeCell
    · decide +kernel
    · exact part_cekj
  · apply takeCell
    · decide +kernel
    · exact part_cekk
  · apply takeCell
    · decide +kernel
    · exact part_cekl
  · apply takeCell
    · decide +kernel
    · exact part_cekm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ceko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cel : scan (.fork initial deck) 15 f_cel 3 1142 251 = true := by decide +kernel
theorem part_cem : scan (.fork initial deck) 15 f_cem 3 1242 252 = true := by decide +kernel
theorem part_ceoo : scan (.fork initial deck) 14 f_ceoo 4 15442 2554 = true := by decide +kernel
theorem part_ceoq : scan (.fork initial deck) 14 f_ceoq 4 17442 2556 = true := by decide +kernel
theorem part_ceor : scan (.fork initial deck) 14 f_ceor 4 18442 2557 = true := by decide +kernel
theorem part_ceos : scan (.fork initial deck) 14 f_ceos 4 19442 2558 = true := by decide +kernel
theorem part_ceo : scan (.fork initial deck) 15 f_ceo 3 1442 254 = true := by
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
    · exact part_ceoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ceoq
  · apply takeCell
    · decide +kernel
    · exact part_ceor
  · apply takeCell
    · decide +kernel
    · exact part_ceos

theorem part_cepb : scan (.fork initial deck) 14 f_cepb 4 2542 2551 = true := by decide +kernel
theorem part_cepe : scan (.fork initial deck) 14 f_cepe 4 5542 2554 = true := by decide +kernel
theorem part_cepj : scan (.fork initial deck) 14 f_cepj 4 10542 2559 = true := by decide +kernel
theorem part_cepl : scan (.fork initial deck) 14 f_cepl 4 12542 2561 = true := by decide +kernel
theorem part_cep : scan (.fork initial deck) 15 f_cep 3 1542 255 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cepb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cepe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cepj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cepl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ceqo : scan (.fork initial deck) 14 f_ceqo 4 15642 2574 = true := by decide +kernel
theorem part_ceqq : scan (.fork initial deck) 14 f_ceqq 4 17642 2576 = true := by decide +kernel
theorem part_ceqs : scan (.fork initial deck) 14 f_ceqs 4 19642 2578 = true := by decide +kernel
theorem part_ceq : scan (.fork initial deck) 15 f_ceq 3 1642 256 = true := by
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
    · exact part_ceqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ceqq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ceqs

theorem part_cera : scan (.fork initial deck) 14 f_cera 4 1742 2570 = true := by decide +kernel
theorem part_cerg : scan (.fork initial deck) 14 f_cerg 4 7742 2576 = true := by decide +kernel
theorem part_cerh : scan (.fork initial deck) 14 f_cerh 4 8742 2577 = true := by decide +kernel
theorem part_cerj : scan (.fork initial deck) 14 f_cerj 4 10742 2579 = true := by decide +kernel
theorem part_cerl : scan (.fork initial deck) 14 f_cerl 4 12742 2581 = true := by decide +kernel
theorem part_cern : scan (.fork initial deck) 14 f_cern 4 14742 2583 = true := by decide +kernel
theorem part_cero : scan (.fork initial deck) 14 f_cero 4 15742 2584 = true := by decide +kernel
theorem part_cer : scan (.fork initial deck) 15 f_cer 3 1742 257 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cera
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cerg
  · apply takeCell
    · decide +kernel
    · exact part_cerh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cerj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cerl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cern
  · apply takeCell
    · decide +kernel
    · exact part_cero
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ces : scan (.fork initial deck) 15 f_ces 3 1842 258 = true := by decide +kernel
theorem part_ce : scan (.fork initial deck) 16 f_ce 2 42 24 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cec
  · apply takeCell
    · decide +kernel
    · exact part_ced
  · apply takeCell
    · decide +kernel
    · exact part_cee
  · apply takeCell
    · decide +kernel
    · exact part_cef
  · apply takeCell
    · decide +kernel
    · exact part_ceg
  · apply takeCell
    · decide +kernel
    · exact part_ceh
  · apply takeCell
    · decide +kernel
    · exact part_cei
  · apply takeCell
    · decide +kernel
    · exact part_cej
  · apply takeCell
    · decide +kernel
    · exact part_cek
  · apply takeCell
    · decide +kernel
    · exact part_cel
  · apply takeCell
    · decide +kernel
    · exact part_cem
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ceo
  · apply takeCell
    · decide +kernel
    · exact part_cep
  · apply takeCell
    · decide +kernel
    · exact part_ceq
  · apply takeCell
    · decide +kernel
    · exact part_cer
  · apply takeCell
    · decide +kernel
    · exact part_ces

theorem part_cfa : scan (.fork initial deck) 15 f_cfa 3 52 250 = true := by decide +kernel
theorem part_cfbb : scan (.fork initial deck) 14 f_cfbb 4 1152 2511 = true := by decide +kernel
theorem part_cfbc : scan (.fork initial deck) 14 f_cfbc 4 2152 2512 = true := by decide +kernel
theorem part_cfbf : scan (.fork initial deck) 14 f_cfbf 4 5152 2515 = true := by decide +kernel
theorem part_cfbg : scan (.fork initial deck) 14 f_cfbg 4 6152 2516 = true := by decide +kernel
theorem part_cfbk : scan (.fork initial deck) 14 f_cfbk 4 10152 2520 = true := by decide +kernel
theorem part_cfbq : scan (.fork initial deck) 14 f_cfbq 4 16152 2526 = true := by decide +kernel
theorem part_cfbs : scan (.fork initial deck) 14 f_cfbs 4 18152 2528 = true := by decide +kernel
theorem part_cfb : scan (.fork initial deck) 15 f_cfb 3 152 251 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfbb
  · apply takeCell
    · decide +kernel
    · exact part_cfbc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfbf
  · apply takeCell
    · decide +kernel
    · exact part_cfbg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfbq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfbs

theorem part_cfc : scan (.fork initial deck) 15 f_cfc 3 252 252 = true := by decide +kernel
theorem part_cfd : scan (.fork initial deck) 15 f_cfd 3 352 253 = true := by decide +kernel
theorem part_cfe : scan (.fork initial deck) 15 f_cfe 3 452 254 = true := by decide +kernel
theorem part_cff : scan (.fork initial deck) 15 f_cff 3 552 255 = true := by decide +kernel
theorem part_cfg : scan (.fork initial deck) 15 f_cfg 3 652 256 = true := by decide +kernel
theorem part_cfh : scan (.fork initial deck) 15 f_cfh 3 752 257 = true := by decide +kernel
theorem part_cfi : scan (.fork initial deck) 15 f_cfi 3 852 258 = true := by decide +kernel
theorem part_cfja : scan (.fork initial deck) 14 f_cfja 4 952 2590 = true := by decide +kernel
theorem part_cfjb : scan (.fork initial deck) 14 f_cfjb 4 1952 2591 = true := by decide +kernel
theorem part_cfjc : scan (.fork initial deck) 14 f_cfjc 4 2952 2592 = true := by decide +kernel
theorem part_cfjd : scan (.fork initial deck) 14 f_cfjd 4 3952 2593 = true := by decide +kernel
theorem part_cfje : scan (.fork initial deck) 14 f_cfje 4 4952 2594 = true := by decide +kernel
theorem part_cfjh : scan (.fork initial deck) 14 f_cfjh 4 7952 2597 = true := by decide +kernel
theorem part_cfjj : scan (.fork initial deck) 14 f_cfjj 4 9952 2599 = true := by decide +kernel
theorem part_cfjk : scan (.fork initial deck) 14 f_cfjk 4 10952 2600 = true := by decide +kernel
theorem part_cfjm : scan (.fork initial deck) 14 f_cfjm 4 12952 2602 = true := by decide +kernel
theorem part_cfjn : scan (.fork initial deck) 14 f_cfjn 4 13952 2603 = true := by decide +kernel
theorem part_cfjp : scan (.fork initial deck) 14 f_cfjp 4 15952 2605 = true := by decide +kernel
theorem part_cfjq : scan (.fork initial deck) 14 f_cfjq 4 16952 2606 = true := by decide +kernel
theorem part_cfj : scan (.fork initial deck) 15 f_cfj 3 952 259 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cfja
  · apply takeCell
    · decide +kernel
    · exact part_cfjb
  · apply takeCell
    · decide +kernel
    · exact part_cfjc
  · apply takeCell
    · decide +kernel
    · exact part_cfjd
  · apply takeCell
    · decide +kernel
    · exact part_cfje
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfjj
  · apply takeCell
    · decide +kernel
    · exact part_cfjk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfjm
  · apply takeCell
    · decide +kernel
    · exact part_cfjn
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfjp
  · apply takeCell
    · decide +kernel
    · exact part_cfjq
  · decide +kernel
  · decide +kernel

theorem part_cfl : scan (.fork initial deck) 15 f_cfl 3 1152 261 = true := by decide +kernel
theorem part_cfn : scan (.fork initial deck) 15 f_cfn 3 1352 263 = true := by decide +kernel
theorem part_cf : scan (.fork initial deck) 16 f_cf 2 52 25 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cfa
  · apply takeCell
    · decide +kernel
    · exact part_cfb
  · apply takeCell
    · decide +kernel
    · exact part_cfc
  · apply takeCell
    · decide +kernel
    · exact part_cfd
  · apply takeCell
    · decide +kernel
    · exact part_cfe
  · apply takeCell
    · decide +kernel
    · exact part_cff
  · apply takeCell
    · decide +kernel
    · exact part_cfg
  · apply takeCell
    · decide +kernel
    · exact part_cfh
  · apply takeCell
    · decide +kernel
    · exact part_cfi
  · apply takeCell
    · decide +kernel
    · exact part_cfj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cfn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cga : scan (.fork initial deck) 15 f_cga 3 62 260 = true := by decide +kernel
theorem part_cgc : scan (.fork initial deck) 15 f_cgc 3 262 262 = true := by decide +kernel
theorem part_cgd : scan (.fork initial deck) 15 f_cgd 3 362 263 = true := by decide +kernel
theorem part_cgeaa : scan (.fork initial deck) 13 f_cgeaa 5 462 26400 = true := by decide +kernel
theorem part_cgeac : scan (.fork initial deck) 13 f_cgeac 5 20462 26402 = true := by decide +kernel
theorem part_cgeag : scan (.fork initial deck) 13 f_cgeag 5 60462 26406 = true := by decide +kernel
theorem part_cgeai : scan (.fork initial deck) 13 f_cgeai 5 80462 26408 = true := by decide +kernel
theorem part_cgeak : scan (.fork initial deck) 13 f_cgeak 5 100462 26410 = true := by decide +kernel
theorem part_cgea : scan (.fork initial deck) 14 f_cgea 4 462 2640 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgeaa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgeac
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgeag
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgeai
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgeak
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgec : scan (.fork initial deck) 14 f_cgec 4 2462 2642 = true := by decide +kernel
theorem part_cged : scan (.fork initial deck) 14 f_cged 4 3462 2643 = true := by decide +kernel
theorem part_cgee : scan (.fork initial deck) 14 f_cgee 4 4462 2644 = true := by decide +kernel
theorem part_cgeg : scan (.fork initial deck) 14 f_cgeg 4 6462 2646 = true := by decide +kernel
theorem part_cgei : scan (.fork initial deck) 14 f_cgei 4 8462 2648 = true := by decide +kernel
theorem part_cgek : scan (.fork initial deck) 14 f_cgek 4 10462 2650 = true := by decide +kernel
theorem part_cgeo : scan (.fork initial deck) 14 f_cgeo 4 14462 2654 = true := by decide +kernel
theorem part_cgep : scan (.fork initial deck) 14 f_cgep 4 15462 2655 = true := by decide +kernel
theorem part_cgeq : scan (.fork initial deck) 14 f_cgeq 4 16462 2656 = true := by decide +kernel
theorem part_cger : scan (.fork initial deck) 14 f_cger 4 17462 2657 = true := by decide +kernel
theorem part_cges : scan (.fork initial deck) 14 f_cges 4 18462 2658 = true := by decide +kernel
theorem part_cge : scan (.fork initial deck) 15 f_cge 3 462 264 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgea
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgec
  · apply takeCell
    · decide +kernel
    · exact part_cged
  · apply takeCell
    · decide +kernel
    · exact part_cgee
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgeg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgek
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgeo
  · apply takeCell
    · decide +kernel
    · exact part_cgep
  · apply takeCell
    · decide +kernel
    · exact part_cgeq
  · apply takeCell
    · decide +kernel
    · exact part_cger
  · apply takeCell
    · decide +kernel
    · exact part_cges

theorem part_cgf : scan (.fork initial deck) 15 f_cgf 3 562 265 = true := by decide +kernel
theorem part_cgga : scan (.fork initial deck) 14 f_cgga 4 662 2660 = true := by decide +kernel
theorem part_cggb : scan (.fork initial deck) 14 f_cggb 4 1662 2661 = true := by decide +kernel
theorem part_cggc : scan (.fork initial deck) 14 f_cggc 4 2662 2662 = true := by decide +kernel
theorem part_cgge : scan (.fork initial deck) 14 f_cgge 4 4662 2664 = true := by decide +kernel
theorem part_cggf : scan (.fork initial deck) 14 f_cggf 4 5662 2665 = true := by decide +kernel
theorem part_cggg : scan (.fork initial deck) 14 f_cggg 4 6662 2666 = true := by decide +kernel
theorem part_cggi : scan (.fork initial deck) 14 f_cggi 4 8662 2668 = true := by decide +kernel
theorem part_cggj : scan (.fork initial deck) 14 f_cggj 4 9662 2669 = true := by decide +kernel
theorem part_cggk : scan (.fork initial deck) 14 f_cggk 4 10662 2670 = true := by decide +kernel
theorem part_cggo : scan (.fork initial deck) 14 f_cggo 4 14662 2674 = true := by decide +kernel
theorem part_cggr : scan (.fork initial deck) 14 f_cggr 4 17662 2677 = true := by decide +kernel
theorem part_cggs : scan (.fork initial deck) 14 f_cggs 4 18662 2678 = true := by decide +kernel
theorem part_cgg : scan (.fork initial deck) 15 f_cgg 3 662 266 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgga
  · apply takeCell
    · decide +kernel
    · exact part_cggb
  · apply takeCell
    · decide +kernel
    · exact part_cggc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgge
  · apply takeCell
    · decide +kernel
    · exact part_cggf
  · apply takeCell
    · decide +kernel
    · exact part_cggg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cggi
  · apply takeCell
    · decide +kernel
    · exact part_cggj
  · apply takeCell
    · decide +kernel
    · exact part_cggk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cggo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cggr
  · apply takeCell
    · decide +kernel
    · exact part_cggs

theorem part_cgha : scan (.fork initial deck) 14 f_cgha 4 762 2670 = true := by decide +kernel
theorem part_cghba : scan (.fork initial deck) 13 f_cghba 5 1762 26710 = true := by decide +kernel
theorem part_cghbb : scan (.fork initial deck) 13 f_cghbb 5 11762 26711 = true := by decide +kernel
theorem part_cghbc : scan (.fork initial deck) 13 f_cghbc 5 21762 26712 = true := by decide +kernel
theorem part_cghbd : scan (.fork initial deck) 13 f_cghbd 5 31762 26713 = true := by decide +kernel
theorem part_cghbg : scan (.fork initial deck) 13 f_cghbg 5 61762 26716 = true := by decide +kernel
theorem part_cghbq : scan (.fork initial deck) 13 f_cghbq 5 161762 26726 = true := by decide +kernel
theorem part_cghb : scan (.fork initial deck) 14 f_cghb 4 1762 2671 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cghba
  · apply takeCell
    · decide +kernel
    · exact part_cghbb
  · apply takeCell
    · decide +kernel
    · exact part_cghbc
  · apply takeCell
    · decide +kernel
    · exact part_cghbd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cghbg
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
    · exact part_cghbq
  · decide +kernel
  · decide +kernel

theorem part_cghc : scan (.fork initial deck) 14 f_cghc 4 2762 2672 = true := by decide +kernel
theorem part_cghj : scan (.fork initial deck) 14 f_cghj 4 9762 2679 = true := by decide +kernel
theorem part_cgh : scan (.fork initial deck) 15 f_cgh 3 762 267 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgha
  · apply takeCell
    · decide +kernel
    · exact part_cghb
  · apply takeCell
    · decide +kernel
    · exact part_cghc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cghj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgie : scan (.fork initial deck) 14 f_cgie 4 4862 2684 = true := by decide +kernel
theorem part_cgig : scan (.fork initial deck) 14 f_cgig 4 6862 2686 = true := by decide +kernel
theorem part_cgih : scan (.fork initial deck) 14 f_cgih 4 7862 2687 = true := by decide +kernel
theorem part_cgii : scan (.fork initial deck) 14 f_cgii 4 8862 2688 = true := by decide +kernel
theorem part_cgimh : scan (.fork initial deck) 13 f_cgimh 5 82862 26927 = true := by decide +kernel
theorem part_cgimi : scan (.fork initial deck) 13 f_cgimi 5 92862 26928 = true := by decide +kernel
theorem part_cgimm : scan (.fork initial deck) 13 f_cgimm 5 132862 26932 = true := by decide +kernel
theorem part_cgimo : scan (.fork initial deck) 13 f_cgimo 5 152862 26934 = true := by decide +kernel
theorem part_cgimr : scan (.fork initial deck) 13 f_cgimr 5 182862 26937 = true := by decide +kernel
theorem part_cgim : scan (.fork initial deck) 14 f_cgim 4 12862 2692 = true := by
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
    · exact part_cgimh
  · apply takeCell
    · decide +kernel
    · exact part_cgimi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgimm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgimo
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgimr
  · decide +kernel

theorem part_cgioo : scan (.fork initial deck) 13 f_cgioo 5 154862 26954 = true := by decide +kernel
theorem part_cgiop : scan (.fork initial deck) 13 f_cgiop 5 164862 26955 = true := by decide +kernel
theorem part_cgioq : scan (.fork initial deck) 13 f_cgioq 5 174862 26956 = true := by decide +kernel
theorem part_cgios : scan (.fork initial deck) 13 f_cgios 5 194862 26958 = true := by decide +kernel
theorem part_cgio : scan (.fork initial deck) 14 f_cgio 4 14862 2694 = true := by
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
    · exact part_cgioo
  · apply takeCell
    · decide +kernel
    · exact part_cgiop
  · apply takeCell
    · decide +kernel
    · exact part_cgioq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgios

theorem part_cgip : scan (.fork initial deck) 14 f_cgip 4 15862 2695 = true := by decide +kernel
theorem part_cgiq : scan (.fork initial deck) 14 f_cgiq 4 16862 2696 = true := by decide +kernel
theorem part_cgir : scan (.fork initial deck) 14 f_cgir 4 17862 2697 = true := by decide +kernel
theorem part_cgis : scan (.fork initial deck) 14 f_cgis 4 18862 2698 = true := by decide +kernel
theorem part_cgi : scan (.fork initial deck) 15 f_cgi 3 862 268 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgig
  · apply takeCell
    · decide +kernel
    · exact part_cgih
  · apply takeCell
    · decide +kernel
    · exact part_cgii
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgim
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgio
  · apply takeCell
    · decide +kernel
    · exact part_cgip
  · apply takeCell
    · decide +kernel
    · exact part_cgiq
  · apply takeCell
    · decide +kernel
    · exact part_cgir
  · apply takeCell
    · decide +kernel
    · exact part_cgis

theorem part_cgjb : scan (.fork initial deck) 14 f_cgjb 4 1962 2691 = true := by decide +kernel
theorem part_cgjd : scan (.fork initial deck) 14 f_cgjd 4 3962 2693 = true := by decide +kernel
theorem part_cgjj : scan (.fork initial deck) 14 f_cgjj 4 9962 2699 = true := by decide +kernel
theorem part_cgjl : scan (.fork initial deck) 14 f_cgjl 4 11962 2701 = true := by decide +kernel
theorem part_cgj : scan (.fork initial deck) 15 f_cgj 3 962 269 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgjb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgjd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgjj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgjl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgkg : scan (.fork initial deck) 14 f_cgkg 4 7062 2706 = true := by decide +kernel
theorem part_cgki : scan (.fork initial deck) 14 f_cgki 4 9062 2708 = true := by decide +kernel
theorem part_cgkk : scan (.fork initial deck) 14 f_cgkk 4 11062 2710 = true := by decide +kernel
theorem part_cgkl : scan (.fork initial deck) 14 f_cgkl 4 12062 2711 = true := by decide +kernel
theorem part_cgkm : scan (.fork initial deck) 14 f_cgkm 4 13062 2712 = true := by decide +kernel
theorem part_cgkoi : scan (.fork initial deck) 13 f_cgkoi 5 95062 27148 = true := by decide +kernel
theorem part_cgkom : scan (.fork initial deck) 13 f_cgkom 5 135062 27152 = true := by decide +kernel
theorem part_cgkoo : scan (.fork initial deck) 13 f_cgkoo 5 155062 27154 = true := by decide +kernel
theorem part_cgkoq : scan (.fork initial deck) 13 f_cgkoq 5 175062 27156 = true := by decide +kernel
theorem part_cgko : scan (.fork initial deck) 14 f_cgko 4 15062 2714 = true := by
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
    · exact part_cgkoi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgkom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgkoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgkoq
  · decide +kernel
  · decide +kernel

theorem part_cgkp : scan (.fork initial deck) 14 f_cgkp 4 16062 2715 = true := by decide +kernel
theorem part_cgkq : scan (.fork initial deck) 14 f_cgkq 4 17062 2716 = true := by decide +kernel
theorem part_cgkr : scan (.fork initial deck) 14 f_cgkr 4 18062 2717 = true := by decide +kernel
theorem part_cgk : scan (.fork initial deck) 15 f_cgk 3 1062 270 = true := by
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
    · exact part_cgkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgkk
  · apply takeCell
    · decide +kernel
    · exact part_cgkl
  · apply takeCell
    · decide +kernel
    · exact part_cgkm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgko
  · apply takeCell
    · decide +kernel
    · exact part_cgkp
  · apply takeCell
    · decide +kernel
    · exact part_cgkq
  · apply takeCell
    · decide +kernel
    · exact part_cgkr
  · decide +kernel

theorem part_cgla : scan (.fork initial deck) 14 f_cgla 4 1162 2710 = true := by decide +kernel
theorem part_cglb : scan (.fork initial deck) 14 f_cglb 4 2162 2711 = true := by decide +kernel
theorem part_cgld : scan (.fork initial deck) 14 f_cgld 4 4162 2713 = true := by decide +kernel
theorem part_cglf : scan (.fork initial deck) 14 f_cglf 4 6162 2715 = true := by decide +kernel
theorem part_cgljf : scan (.fork initial deck) 13 f_cgljf 5 60162 27195 = true := by decide +kernel
theorem part_cgljg : scan (.fork initial deck) 13 f_cgljg 5 70162 27196 = true := by decide +kernel
theorem part_cgljj : scan (.fork initial deck) 13 f_cgljj 5 100162 27199 = true := by decide +kernel
theorem part_cgljl : scan (.fork initial deck) 13 f_cgljl 5 120162 27201 = true := by decide +kernel
theorem part_cglj : scan (.fork initial deck) 14 f_cglj 4 10162 2719 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgljf
  · apply takeCell
    · decide +kernel
    · exact part_cgljg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgljj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgljl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgl : scan (.fork initial deck) 15 f_cgl 3 1162 271 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgla
  · apply takeCell
    · decide +kernel
    · exact part_cglb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgld
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cglf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cglj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgmi : scan (.fork initial deck) 14 f_cgmi 4 9262 2728 = true := by decide +kernel
theorem part_cgmk : scan (.fork initial deck) 14 f_cgmk 4 11262 2730 = true := by decide +kernel
theorem part_cgmm : scan (.fork initial deck) 14 f_cgmm 4 13262 2732 = true := by decide +kernel
theorem part_cgmo : scan (.fork initial deck) 14 f_cgmo 4 15262 2734 = true := by decide +kernel
theorem part_cgmp : scan (.fork initial deck) 14 f_cgmp 4 16262 2735 = true := by decide +kernel
theorem part_cgmq : scan (.fork initial deck) 14 f_cgmq 4 17262 2736 = true := by decide +kernel
theorem part_cgms : scan (.fork initial deck) 14 f_cgms 4 19262 2738 = true := by decide +kernel
theorem part_cgm : scan (.fork initial deck) 15 f_cgm 3 1262 272 = true := by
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
    · exact part_cgmi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgmk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgmm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgmo
  · apply takeCell
    · decide +kernel
    · exact part_cgmp
  · apply takeCell
    · decide +kernel
    · exact part_cgmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgms

theorem part_cgn : scan (.fork initial deck) 15 f_cgn 3 1362 273 = true := by decide +kernel
theorem part_cgoe : scan (.fork initial deck) 14 f_cgoe 4 5462 2744 = true := by decide +kernel
theorem part_cgok : scan (.fork initial deck) 14 f_cgok 4 11462 2750 = true := by decide +kernel
theorem part_cgol : scan (.fork initial deck) 14 f_cgol 4 12462 2751 = true := by decide +kernel
theorem part_cgom : scan (.fork initial deck) 14 f_cgom 4 13462 2752 = true := by decide +kernel
theorem part_cgoo : scan (.fork initial deck) 14 f_cgoo 4 15462 2754 = true := by decide +kernel
theorem part_cgoq : scan (.fork initial deck) 14 f_cgoq 4 17462 2756 = true := by decide +kernel
theorem part_cgor : scan (.fork initial deck) 14 f_cgor 4 18462 2757 = true := by decide +kernel
theorem part_cgos : scan (.fork initial deck) 14 f_cgos 4 19462 2758 = true := by decide +kernel
theorem part_cgo : scan (.fork initial deck) 15 f_cgo 3 1462 274 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgoe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgok
  · apply takeCell
    · decide +kernel
    · exact part_cgol
  · apply takeCell
    · decide +kernel
    · exact part_cgom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgoq
  · apply takeCell
    · decide +kernel
    · exact part_cgor
  · apply takeCell
    · decide +kernel
    · exact part_cgos

theorem part_cgpa : scan (.fork initial deck) 14 f_cgpa 4 1562 2750 = true := by decide +kernel
theorem part_cgpb : scan (.fork initial deck) 14 f_cgpb 4 2562 2751 = true := by decide +kernel
theorem part_cgpf : scan (.fork initial deck) 14 f_cgpf 4 6562 2755 = true := by decide +kernel
theorem part_cgph : scan (.fork initial deck) 14 f_cgph 4 8562 2757 = true := by decide +kernel
theorem part_cgpj : scan (.fork initial deck) 14 f_cgpj 4 10562 2759 = true := by decide +kernel
theorem part_cgpk : scan (.fork initial deck) 14 f_cgpk 4 11562 2760 = true := by decide +kernel
theorem part_cgp : scan (.fork initial deck) 15 f_cgp 3 1562 275 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgpa
  · apply takeCell
    · decide +kernel
    · exact part_cgpb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgpf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgpj
  · apply takeCell
    · decide +kernel
    · exact part_cgpk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgqa : scan (.fork initial deck) 14 f_cgqa 4 1662 2760 = true := by decide +kernel
theorem part_cgqe : scan (.fork initial deck) 14 f_cgqe 4 5662 2764 = true := by decide +kernel
theorem part_cgql : scan (.fork initial deck) 14 f_cgql 4 12662 2771 = true := by decide +kernel
theorem part_cgqm : scan (.fork initial deck) 14 f_cgqm 4 13662 2772 = true := by decide +kernel
theorem part_cgqo : scan (.fork initial deck) 14 f_cgqo 4 15662 2774 = true := by decide +kernel
theorem part_cgqq : scan (.fork initial deck) 14 f_cgqq 4 17662 2776 = true := by decide +kernel
theorem part_cgqr : scan (.fork initial deck) 14 f_cgqr 4 18662 2777 = true := by decide +kernel
theorem part_cgqs : scan (.fork initial deck) 14 f_cgqs 4 19662 2778 = true := by decide +kernel
theorem part_cgq : scan (.fork initial deck) 15 f_cgq 3 1662 276 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgqe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgql
  · apply takeCell
    · decide +kernel
    · exact part_cgqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgqq
  · apply takeCell
    · decide +kernel
    · exact part_cgqr
  · apply takeCell
    · decide +kernel
    · exact part_cgqs

theorem part_cgra : scan (.fork initial deck) 14 f_cgra 4 1762 2770 = true := by decide +kernel
theorem part_cgrb : scan (.fork initial deck) 14 f_cgrb 4 2762 2771 = true := by decide +kernel
theorem part_cgre : scan (.fork initial deck) 14 f_cgre 4 5762 2774 = true := by decide +kernel
theorem part_cgrf : scan (.fork initial deck) 14 f_cgrf 4 6762 2775 = true := by decide +kernel
theorem part_cgrh : scan (.fork initial deck) 14 f_cgrh 4 8762 2777 = true := by decide +kernel
theorem part_cgrj : scan (.fork initial deck) 14 f_cgrj 4 10762 2779 = true := by decide +kernel
theorem part_cgr : scan (.fork initial deck) 15 f_cgr 3 1762 277 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cgra
  · apply takeCell
    · decide +kernel
    · exact part_cgrb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgre
  · apply takeCell
    · decide +kernel
    · exact part_cgrf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgrh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cgs : scan (.fork initial deck) 15 f_cgs 3 1862 278 = true := by decide +kernel
theorem part_cg : scan (.fork initial deck) 16 f_cg 2 62 26 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cgc
  · apply takeCell
    · decide +kernel
    · exact part_cgd
  · apply takeCell
    · decide +kernel
    · exact part_cge
  · apply takeCell
    · decide +kernel
    · exact part_cgf
  · apply takeCell
    · decide +kernel
    · exact part_cgg
  · apply takeCell
    · decide +kernel
    · exact part_cgh
  · apply takeCell
    · decide +kernel
    · exact part_cgi
  · apply takeCell
    · decide +kernel
    · exact part_cgj
  · apply takeCell
    · decide +kernel
    · exact part_cgk
  · apply takeCell
    · decide +kernel
    · exact part_cgl
  · apply takeCell
    · decide +kernel
    · exact part_cgm
  · apply takeCell
    · decide +kernel
    · exact part_cgn
  · apply takeCell
    · decide +kernel
    · exact part_cgo
  · apply takeCell
    · decide +kernel
    · exact part_cgp
  · apply takeCell
    · decide +kernel
    · exact part_cgq
  · apply takeCell
    · decide +kernel
    · exact part_cgr
  · apply takeCell
    · decide +kernel
    · exact part_cgs

theorem part_cha : scan (.fork initial deck) 15 f_cha 3 72 270 = true := by decide +kernel
theorem part_chba : scan (.fork initial deck) 14 f_chba 4 172 2710 = true := by decide +kernel
theorem part_chbb : scan (.fork initial deck) 14 f_chbb 4 1172 2711 = true := by decide +kernel
theorem part_chbc : scan (.fork initial deck) 14 f_chbc 4 2172 2712 = true := by decide +kernel
theorem part_chbe : scan (.fork initial deck) 14 f_chbe 4 4172 2714 = true := by decide +kernel
theorem part_chbi : scan (.fork initial deck) 14 f_chbi 4 8172 2718 = true := by decide +kernel
theorem part_chbk : scan (.fork initial deck) 14 f_chbk 4 10172 2720 = true := by decide +kernel
theorem part_chbo : scan (.fork initial deck) 14 f_chbo 4 14172 2724 = true := by decide +kernel
theorem part_chb : scan (.fork initial deck) 15 f_chb 3 172 271 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_chba
  · apply takeCell
    · decide +kernel
    · exact part_chbb
  · apply takeCell
    · decide +kernel
    · exact part_chbc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chbe
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chbi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chbo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_chc : scan (.fork initial deck) 15 f_chc 3 272 272 = true := by decide +kernel
theorem part_chd : scan (.fork initial deck) 15 f_chd 3 372 273 = true := by decide +kernel
theorem part_che : scan (.fork initial deck) 15 f_che 3 472 274 = true := by decide +kernel
theorem part_chf : scan (.fork initial deck) 15 f_chf 3 572 275 = true := by decide +kernel
theorem part_chgb : scan (.fork initial deck) 14 f_chgb 4 1672 2761 = true := by decide +kernel
theorem part_chgc : scan (.fork initial deck) 14 f_chgc 4 2672 2762 = true := by decide +kernel
theorem part_chgf : scan (.fork initial deck) 14 f_chgf 4 5672 2765 = true := by decide +kernel
theorem part_chgg : scan (.fork initial deck) 14 f_chgg 4 6672 2766 = true := by decide +kernel
theorem part_chg : scan (.fork initial deck) 15 f_chg 3 672 276 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chgb
  · apply takeCell
    · decide +kernel
    · exact part_chgc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chgf
  · apply takeCell
    · decide +kernel
    · exact part_chgg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_chh : scan (.fork initial deck) 15 f_chh 3 772 277 = true := by decide +kernel
theorem part_chid : scan (.fork initial deck) 14 f_chid 4 3872 2783 = true := by decide +kernel
theorem part_chie : scan (.fork initial deck) 14 f_chie 4 4872 2784 = true := by decide +kernel
theorem part_chif : scan (.fork initial deck) 14 f_chif 4 5872 2785 = true := by decide +kernel
theorem part_chih : scan (.fork initial deck) 14 f_chih 4 7872 2787 = true := by decide +kernel
theorem part_chii : scan (.fork initial deck) 14 f_chii 4 8872 2788 = true := by decide +kernel
theorem part_chij : scan (.fork initial deck) 14 f_chij 4 9872 2789 = true := by decide +kernel
theorem part_chi : scan (.fork initial deck) 15 f_chi 3 872 278 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chid
  · apply takeCell
    · decide +kernel
    · exact part_chie
  · apply takeCell
    · decide +kernel
    · exact part_chif
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chih
  · apply takeCell
    · decide +kernel
    · exact part_chii
  · apply takeCell
    · decide +kernel
    · exact part_chij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_chjb : scan (.fork initial deck) 14 f_chjb 4 1972 2791 = true := by decide +kernel
theorem part_chjd : scan (.fork initial deck) 14 f_chjd 4 3972 2793 = true := by decide +kernel
theorem part_chjf : scan (.fork initial deck) 14 f_chjf 4 5972 2795 = true := by decide +kernel
theorem part_chjh : scan (.fork initial deck) 14 f_chjh 4 7972 2797 = true := by decide +kernel
theorem part_chjj : scan (.fork initial deck) 14 f_chjj 4 9972 2799 = true := by decide +kernel
theorem part_chjk : scan (.fork initial deck) 14 f_chjk 4 10972 2800 = true := by decide +kernel
theorem part_chjl : scan (.fork initial deck) 14 f_chjl 4 11972 2801 = true := by decide +kernel
theorem part_chjm : scan (.fork initial deck) 14 f_chjm 4 12972 2802 = true := by decide +kernel
theorem part_chjn : scan (.fork initial deck) 14 f_chjn 4 13972 2803 = true := by decide +kernel
theorem part_chjo : scan (.fork initial deck) 14 f_chjo 4 14972 2804 = true := by decide +kernel
theorem part_chj : scan (.fork initial deck) 15 f_chj 3 972 279 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chjb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chjh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chjj
  · apply takeCell
    · decide +kernel
    · exact part_chjk
  · apply takeCell
    · decide +kernel
    · exact part_chjl
  · apply takeCell
    · decide +kernel
    · exact part_chjm
  · apply takeCell
    · decide +kernel
    · exact part_chjn
  · apply takeCell
    · decide +kernel
    · exact part_chjo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_chk : scan (.fork initial deck) 15 f_chk 3 1072 280 = true := by decide +kernel
theorem part_chm : scan (.fork initial deck) 15 f_chm 3 1272 282 = true := by decide +kernel
theorem part_chn : scan (.fork initial deck) 15 f_chn 3 1372 283 = true := by decide +kernel
theorem part_ch : scan (.fork initial deck) 16 f_ch 2 72 27 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cha
  · apply takeCell
    · decide +kernel
    · exact part_chb
  · apply takeCell
    · decide +kernel
    · exact part_chc
  · apply takeCell
    · decide +kernel
    · exact part_chd
  · apply takeCell
    · decide +kernel
    · exact part_che
  · apply takeCell
    · decide +kernel
    · exact part_chf
  · apply takeCell
    · decide +kernel
    · exact part_chg
  · apply takeCell
    · decide +kernel
    · exact part_chh
  · apply takeCell
    · decide +kernel
    · exact part_chi
  · apply takeCell
    · decide +kernel
    · exact part_chj
  · apply takeCell
    · decide +kernel
    · exact part_chk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_chm
  · apply takeCell
    · decide +kernel
    · exact part_chn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cia : scan (.fork initial deck) 15 f_cia 3 82 280 = true := by decide +kernel
theorem part_cic : scan (.fork initial deck) 15 f_cic 3 282 282 = true := by decide +kernel
theorem part_cie : scan (.fork initial deck) 15 f_cie 3 482 284 = true := by decide +kernel
theorem part_cif : scan (.fork initial deck) 15 f_cif 3 582 285 = true := by decide +kernel
theorem part_ciga : scan (.fork initial deck) 14 f_ciga 4 682 2860 = true := by decide +kernel
theorem part_cigc : scan (.fork initial deck) 14 f_cigc 4 2682 2862 = true := by decide +kernel
theorem part_cigg : scan (.fork initial deck) 14 f_cigg 4 6682 2866 = true := by decide +kernel
theorem part_cigh : scan (.fork initial deck) 14 f_cigh 4 7682 2867 = true := by decide +kernel
theorem part_cigi : scan (.fork initial deck) 14 f_cigi 4 8682 2868 = true := by decide +kernel
theorem part_cigj : scan (.fork initial deck) 14 f_cigj 4 9682 2869 = true := by decide +kernel
theorem part_cigk : scan (.fork initial deck) 14 f_cigk 4 10682 2870 = true := by decide +kernel
theorem part_cigm : scan (.fork initial deck) 14 f_cigm 4 12682 2872 = true := by decide +kernel
theorem part_cig : scan (.fork initial deck) 15 f_cig 3 682 286 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ciga
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cigc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cigg
  · apply takeCell
    · decide +kernel
    · exact part_cigh
  · apply takeCell
    · decide +kernel
    · exact part_cigi
  · apply takeCell
    · decide +kernel
    · exact part_cigj
  · apply takeCell
    · decide +kernel
    · exact part_cigk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cigm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cih : scan (.fork initial deck) 15 f_cih 3 782 287 = true := by decide +kernel
theorem part_ciib : scan (.fork initial deck) 14 f_ciib 4 1882 2881 = true := by decide +kernel
theorem part_ciic : scan (.fork initial deck) 14 f_ciic 4 2882 2882 = true := by decide +kernel
theorem part_ciie : scan (.fork initial deck) 14 f_ciie 4 4882 2884 = true := by decide +kernel
theorem part_ciig : scan (.fork initial deck) 14 f_ciig 4 6882 2886 = true := by decide +kernel
theorem part_ciih : scan (.fork initial deck) 14 f_ciih 4 7882 2887 = true := by decide +kernel
theorem part_ciii : scan (.fork initial deck) 14 f_ciii 4 8882 2888 = true := by decide +kernel
theorem part_ciij : scan (.fork initial deck) 14 f_ciij 4 9882 2889 = true := by decide +kernel
theorem part_ciik : scan (.fork initial deck) 14 f_ciik 4 10882 2890 = true := by decide +kernel
theorem part_ciim : scan (.fork initial deck) 14 f_ciim 4 12882 2892 = true := by decide +kernel
theorem part_ciin : scan (.fork initial deck) 14 f_ciin 4 13882 2893 = true := by decide +kernel
theorem part_ciio : scan (.fork initial deck) 14 f_ciio 4 14882 2894 = true := by decide +kernel
theorem part_ciiq : scan (.fork initial deck) 14 f_ciiq 4 16882 2896 = true := by decide +kernel
theorem part_ciis : scan (.fork initial deck) 14 f_ciis 4 18882 2898 = true := by decide +kernel
theorem part_cii : scan (.fork initial deck) 15 f_cii 3 882 288 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciib
  · apply takeCell
    · decide +kernel
    · exact part_ciic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciie
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciig
  · apply takeCell
    · decide +kernel
    · exact part_ciih
  · apply takeCell
    · decide +kernel
    · exact part_ciii
  · apply takeCell
    · decide +kernel
    · exact part_ciij
  · apply takeCell
    · decide +kernel
    · exact part_ciik
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciim
  · apply takeCell
    · decide +kernel
    · exact part_ciin
  · apply takeCell
    · decide +kernel
    · exact part_ciio
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciiq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciis

theorem part_cij : scan (.fork initial deck) 15 f_cij 3 982 289 = true := by decide +kernel
theorem part_cikd : scan (.fork initial deck) 14 f_cikd 4 4082 2903 = true := by decide +kernel
theorem part_cike : scan (.fork initial deck) 14 f_cike 4 5082 2904 = true := by decide +kernel
theorem part_cikg : scan (.fork initial deck) 14 f_cikg 4 7082 2906 = true := by decide +kernel
theorem part_ciki : scan (.fork initial deck) 14 f_ciki 4 9082 2908 = true := by decide +kernel
theorem part_cikl : scan (.fork initial deck) 14 f_cikl 4 12082 2911 = true := by decide +kernel
theorem part_cikm : scan (.fork initial deck) 14 f_cikm 4 13082 2912 = true := by decide +kernel
theorem part_ciko : scan (.fork initial deck) 14 f_ciko 4 15082 2914 = true := by decide +kernel
theorem part_cikp : scan (.fork initial deck) 14 f_cikp 4 16082 2915 = true := by decide +kernel
theorem part_cikq : scan (.fork initial deck) 14 f_cikq 4 17082 2916 = true := by decide +kernel
theorem part_cikr : scan (.fork initial deck) 14 f_cikr 4 18082 2917 = true := by decide +kernel
theorem part_cik : scan (.fork initial deck) 15 f_cik 3 1082 290 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cikd
  · apply takeCell
    · decide +kernel
    · exact part_cike
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cikg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciki
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cikl
  · apply takeCell
    · decide +kernel
    · exact part_cikm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciko
  · apply takeCell
    · decide +kernel
    · exact part_cikp
  · apply takeCell
    · decide +kernel
    · exact part_cikq
  · apply takeCell
    · decide +kernel
    · exact part_cikr
  · decide +kernel

theorem part_cil : scan (.fork initial deck) 15 f_cil 3 1182 291 = true := by decide +kernel
theorem part_cimf : scan (.fork initial deck) 14 f_cimf 4 6282 2925 = true := by decide +kernel
theorem part_cimg : scan (.fork initial deck) 14 f_cimg 4 7282 2926 = true := by decide +kernel
theorem part_cimi : scan (.fork initial deck) 14 f_cimi 4 9282 2928 = true := by decide +kernel
theorem part_cimj : scan (.fork initial deck) 14 f_cimj 4 10282 2929 = true := by decide +kernel
theorem part_cimk : scan (.fork initial deck) 14 f_cimk 4 11282 2930 = true := by decide +kernel
theorem part_ciml : scan (.fork initial deck) 14 f_ciml 4 12282 2931 = true := by decide +kernel
theorem part_cimm : scan (.fork initial deck) 14 f_cimm 4 13282 2932 = true := by decide +kernel
theorem part_cimo : scan (.fork initial deck) 14 f_cimo 4 15282 2934 = true := by decide +kernel
theorem part_cimp : scan (.fork initial deck) 14 f_cimp 4 16282 2935 = true := by decide +kernel
theorem part_cimq : scan (.fork initial deck) 14 f_cimq 4 17282 2936 = true := by decide +kernel
theorem part_cimr : scan (.fork initial deck) 14 f_cimr 4 18282 2937 = true := by decide +kernel
theorem part_cims : scan (.fork initial deck) 14 f_cims 4 19282 2938 = true := by decide +kernel
theorem part_cim : scan (.fork initial deck) 15 f_cim 3 1282 292 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cimf
  · apply takeCell
    · decide +kernel
    · exact part_cimg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cimi
  · apply takeCell
    · decide +kernel
    · exact part_cimj
  · apply takeCell
    · decide +kernel
    · exact part_cimk
  · apply takeCell
    · decide +kernel
    · exact part_ciml
  · apply takeCell
    · decide +kernel
    · exact part_cimm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cimo
  · apply takeCell
    · decide +kernel
    · exact part_cimp
  · apply takeCell
    · decide +kernel
    · exact part_cimq
  · apply takeCell
    · decide +kernel
    · exact part_cimr
  · apply takeCell
    · decide +kernel
    · exact part_cims

theorem part_cinb : scan (.fork initial deck) 14 f_cinb 4 2382 2931 = true := by decide +kernel
theorem part_cinf : scan (.fork initial deck) 14 f_cinf 4 6382 2935 = true := by decide +kernel
theorem part_cing : scan (.fork initial deck) 14 f_cing 4 7382 2936 = true := by decide +kernel
theorem part_cinh : scan (.fork initial deck) 14 f_cinh 4 8382 2937 = true := by decide +kernel
theorem part_cini : scan (.fork initial deck) 14 f_cini 4 9382 2938 = true := by decide +kernel
theorem part_cinj : scan (.fork initial deck) 14 f_cinj 4 10382 2939 = true := by decide +kernel
theorem part_cink : scan (.fork initial deck) 14 f_cink 4 11382 2940 = true := by decide +kernel
theorem part_cinp : scan (.fork initial deck) 14 f_cinp 4 16382 2945 = true := by decide +kernel
theorem part_cinq : scan (.fork initial deck) 14 f_cinq 4 17382 2946 = true := by decide +kernel
theorem part_cin : scan (.fork initial deck) 15 f_cin 3 1382 293 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cinb
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cinf
  · apply takeCell
    · decide +kernel
    · exact part_cing
  · apply takeCell
    · decide +kernel
    · exact part_cinh
  · apply takeCell
    · decide +kernel
    · exact part_cini
  · apply takeCell
    · decide +kernel
    · exact part_cinj
  · apply takeCell
    · decide +kernel
    · exact part_cink
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cinp
  · apply takeCell
    · decide +kernel
    · exact part_cinq
  · decide +kernel
  · decide +kernel

theorem part_cioi : scan (.fork initial deck) 14 f_cioi 4 9482 2948 = true := by decide +kernel
theorem part_cioj : scan (.fork initial deck) 14 f_cioj 4 10482 2949 = true := by decide +kernel
theorem part_ciok : scan (.fork initial deck) 14 f_ciok 4 11482 2950 = true := by decide +kernel
theorem part_ciom : scan (.fork initial deck) 14 f_ciom 4 13482 2952 = true := by decide +kernel
theorem part_cion : scan (.fork initial deck) 14 f_cion 4 14482 2953 = true := by decide +kernel
theorem part_cioo : scan (.fork initial deck) 14 f_cioo 4 15482 2954 = true := by decide +kernel
theorem part_ciop : scan (.fork initial deck) 14 f_ciop 4 16482 2955 = true := by decide +kernel
theorem part_cioq : scan (.fork initial deck) 14 f_cioq 4 17482 2956 = true := by decide +kernel
theorem part_cior : scan (.fork initial deck) 14 f_cior 4 18482 2957 = true := by decide +kernel
theorem part_cios : scan (.fork initial deck) 14 f_cios 4 19482 2958 = true := by decide +kernel
theorem part_cio : scan (.fork initial deck) 15 f_cio 3 1482 294 = true := by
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
    · exact part_cioi
  · apply takeCell
    · decide +kernel
    · exact part_cioj
  · apply takeCell
    · decide +kernel
    · exact part_ciok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciom
  · apply takeCell
    · decide +kernel
    · exact part_cion
  · apply takeCell
    · decide +kernel
    · exact part_cioo
  · apply takeCell
    · decide +kernel
    · exact part_ciop
  · apply takeCell
    · decide +kernel
    · exact part_cioq
  · apply takeCell
    · decide +kernel
    · exact part_cior
  · apply takeCell
    · decide +kernel
    · exact part_cios

theorem part_cipb : scan (.fork initial deck) 14 f_cipb 4 2582 2951 = true := by decide +kernel
theorem part_cipd : scan (.fork initial deck) 14 f_cipd 4 4582 2953 = true := by decide +kernel
theorem part_ciph : scan (.fork initial deck) 14 f_ciph 4 8582 2957 = true := by decide +kernel
theorem part_cipj : scan (.fork initial deck) 14 f_cipj 4 10582 2959 = true := by decide +kernel
theorem part_cipk : scan (.fork initial deck) 14 f_cipk 4 11582 2960 = true := by decide +kernel
theorem part_cipl : scan (.fork initial deck) 14 f_cipl 4 12582 2961 = true := by decide +kernel
theorem part_cipm : scan (.fork initial deck) 14 f_cipm 4 13582 2962 = true := by decide +kernel
theorem part_cipn : scan (.fork initial deck) 14 f_cipn 4 14582 2963 = true := by decide +kernel
theorem part_cipo : scan (.fork initial deck) 14 f_cipo 4 15582 2964 = true := by decide +kernel
theorem part_cip : scan (.fork initial deck) 15 f_cip 3 1582 295 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cipb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cipd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cipj
  · apply takeCell
    · decide +kernel
    · exact part_cipk
  · apply takeCell
    · decide +kernel
    · exact part_cipl
  · apply takeCell
    · decide +kernel
    · exact part_cipm
  · apply takeCell
    · decide +kernel
    · exact part_cipn
  · apply takeCell
    · decide +kernel
    · exact part_cipo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ciqj : scan (.fork initial deck) 14 f_ciqj 4 10682 2969 = true := by decide +kernel
theorem part_ciqk : scan (.fork initial deck) 14 f_ciqk 4 11682 2970 = true := by decide +kernel
theorem part_ciqm : scan (.fork initial deck) 14 f_ciqm 4 13682 2972 = true := by decide +kernel
theorem part_ciqo : scan (.fork initial deck) 14 f_ciqo 4 15682 2974 = true := by decide +kernel
theorem part_ciqq : scan (.fork initial deck) 14 f_ciqq 4 17682 2976 = true := by decide +kernel
theorem part_ciq : scan (.fork initial deck) 15 f_ciq 3 1682 296 = true := by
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
    · exact part_ciqj
  · apply takeCell
    · decide +kernel
    · exact part_ciqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ciqq
  · decide +kernel
  · decide +kernel

theorem part_cir : scan (.fork initial deck) 15 f_cir 3 1782 297 = true := by decide +kernel
theorem part_cism : scan (.fork initial deck) 14 f_cism 4 13882 2992 = true := by decide +kernel
theorem part_cisn : scan (.fork initial deck) 14 f_cisn 4 14882 2993 = true := by decide +kernel
theorem part_ciso : scan (.fork initial deck) 14 f_ciso 4 15882 2994 = true := by decide +kernel
theorem part_cisq : scan (.fork initial deck) 14 f_cisq 4 17882 2996 = true := by decide +kernel
theorem part_cisr : scan (.fork initial deck) 14 f_cisr 4 18882 2997 = true := by decide +kernel
theorem part_ciss : scan (.fork initial deck) 14 f_ciss 4 19882 2998 = true := by decide +kernel
theorem part_cis : scan (.fork initial deck) 15 f_cis 3 1882 298 = true := by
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
    · exact part_cism
  · apply takeCell
    · decide +kernel
    · exact part_cisn
  · apply takeCell
    · decide +kernel
    · exact part_ciso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cisq
  · apply takeCell
    · decide +kernel
    · exact part_cisr
  · apply takeCell
    · decide +kernel
    · exact part_ciss

theorem part_ci : scan (.fork initial deck) 16 f_ci 2 82 28 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cia
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cic
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cie
  · apply takeCell
    · decide +kernel
    · exact part_cif
  · apply takeCell
    · decide +kernel
    · exact part_cig
  · apply takeCell
    · decide +kernel
    · exact part_cih
  · apply takeCell
    · decide +kernel
    · exact part_cii
  · apply takeCell
    · decide +kernel
    · exact part_cij
  · apply takeCell
    · decide +kernel
    · exact part_cik
  · apply takeCell
    · decide +kernel
    · exact part_cil
  · apply takeCell
    · decide +kernel
    · exact part_cim
  · apply takeCell
    · decide +kernel
    · exact part_cin
  · apply takeCell
    · decide +kernel
    · exact part_cio
  · apply takeCell
    · decide +kernel
    · exact part_cip
  · apply takeCell
    · decide +kernel
    · exact part_ciq
  · apply takeCell
    · decide +kernel
    · exact part_cir
  · apply takeCell
    · decide +kernel
    · exact part_cis

theorem part_cja : scan (.fork initial deck) 15 f_cja 3 92 290 = true := by decide +kernel
theorem part_cjba : scan (.fork initial deck) 14 f_cjba 4 192 2910 = true := by decide +kernel
theorem part_cjbb : scan (.fork initial deck) 14 f_cjbb 4 1192 2911 = true := by decide +kernel
theorem part_cjbc : scan (.fork initial deck) 14 f_cjbc 4 2192 2912 = true := by decide +kernel
theorem part_cjbe : scan (.fork initial deck) 14 f_cjbe 4 4192 2914 = true := by decide +kernel
theorem part_cjbf : scan (.fork initial deck) 14 f_cjbf 4 5192 2915 = true := by decide +kernel
theorem part_cjbg : scan (.fork initial deck) 14 f_cjbg 4 6192 2916 = true := by decide +kernel
theorem part_cjbi : scan (.fork initial deck) 14 f_cjbi 4 8192 2918 = true := by decide +kernel
theorem part_cjb : scan (.fork initial deck) 15 f_cjb 3 192 291 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cjba
  · apply takeCell
    · decide +kernel
    · exact part_cjbb
  · apply takeCell
    · decide +kernel
    · exact part_cjbc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjbe
  · apply takeCell
    · decide +kernel
    · exact part_cjbf
  · apply takeCell
    · decide +kernel
    · exact part_cjbg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjbi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cjc : scan (.fork initial deck) 15 f_cjc 3 292 292 = true := by decide +kernel
theorem part_cjdb : scan (.fork initial deck) 14 f_cjdb 4 1392 2931 = true := by decide +kernel
theorem part_cjdd : scan (.fork initial deck) 14 f_cjdd 4 3392 2933 = true := by decide +kernel
theorem part_cjde : scan (.fork initial deck) 14 f_cjde 4 4392 2934 = true := by decide +kernel
theorem part_cjdf : scan (.fork initial deck) 14 f_cjdf 4 5392 2935 = true := by decide +kernel
theorem part_cjdg : scan (.fork initial deck) 14 f_cjdg 4 6392 2936 = true := by decide +kernel
theorem part_cjdi : scan (.fork initial deck) 14 f_cjdi 4 8392 2938 = true := by decide +kernel
theorem part_cjd : scan (.fork initial deck) 15 f_cjd 3 392 293 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjdb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjdd
  · apply takeCell
    · decide +kernel
    · exact part_cjde
  · apply takeCell
    · decide +kernel
    · exact part_cjdf
  · apply takeCell
    · decide +kernel
    · exact part_cjdg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjdi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cjfd : scan (.fork initial deck) 14 f_cjfd 4 3592 2953 = true := by decide +kernel
theorem part_cjfg : scan (.fork initial deck) 14 f_cjfg 4 6592 2956 = true := by decide +kernel
theorem part_cjfh : scan (.fork initial deck) 14 f_cjfh 4 7592 2957 = true := by decide +kernel
theorem part_cjfi : scan (.fork initial deck) 14 f_cjfi 4 8592 2958 = true := by decide +kernel
theorem part_cjfj : scan (.fork initial deck) 14 f_cjfj 4 9592 2959 = true := by decide +kernel
theorem part_cjfl : scan (.fork initial deck) 14 f_cjfl 4 11592 2961 = true := by decide +kernel
theorem part_cjfn : scan (.fork initial deck) 14 f_cjfn 4 13592 2963 = true := by decide +kernel
theorem part_cjfo : scan (.fork initial deck) 14 f_cjfo 4 14592 2964 = true := by decide +kernel
theorem part_cjfq : scan (.fork initial deck) 14 f_cjfq 4 16592 2966 = true := by decide +kernel
theorem part_cjfs : scan (.fork initial deck) 14 f_cjfs 4 18592 2968 = true := by decide +kernel
theorem part_cjf : scan (.fork initial deck) 15 f_cjf 3 592 295 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjfd
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjfg
  · apply takeCell
    · decide +kernel
    · exact part_cjfh
  · apply takeCell
    · decide +kernel
    · exact part_cjfi
  · apply takeCell
    · decide +kernel
    · exact part_cjfj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjfl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjfn
  · apply takeCell
    · decide +kernel
    · exact part_cjfo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjfq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjfs

theorem part_cjgb : scan (.fork initial deck) 14 f_cjgb 4 1692 2961 = true := by decide +kernel
theorem part_cjgdi : scan (.fork initial deck) 13 f_cjgdi 5 83692 29638 = true := by decide +kernel
theorem part_cjgdj : scan (.fork initial deck) 13 f_cjgdj 5 93692 29639 = true := by decide +kernel
theorem part_cjgdk : scan (.fork initial deck) 13 f_cjgdk 5 103692 29640 = true := by decide +kernel
theorem part_cjgdp : scan (.fork initial deck) 13 f_cjgdp 5 153692 29645 = true := by decide +kernel
theorem part_cjgd : scan (.fork initial deck) 14 f_cjgd 4 3692 2963 = true := by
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
    · exact part_cjgdi
  · apply takeCell
    · decide +kernel
    · exact part_cjgdj
  · apply takeCell
    · decide +kernel
    · exact part_cjgdk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjgdp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cjge : scan (.fork initial deck) 14 f_cjge 4 4692 2964 = true := by decide +kernel
theorem part_cjgh : scan (.fork initial deck) 14 f_cjgh 4 7692 2967 = true := by decide +kernel
theorem part_cjgn : scan (.fork initial deck) 14 f_cjgn 4 13692 2973 = true := by decide +kernel
theorem part_cjg : scan (.fork initial deck) 15 f_cjg 3 692 296 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjgb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjgd
  · apply takeCell
    · decide +kernel
    · exact part_cjge
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjgh
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjgn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cjh : scan (.fork initial deck) 15 f_cjh 3 792 297 = true := by decide +kernel
theorem part_cji : scan (.fork initial deck) 15 f_cji 3 892 298 = true := by decide +kernel
theorem part_cjjd : scan (.fork initial deck) 14 f_cjjd 4 3992 2993 = true := by decide +kernel
theorem part_cjjj : scan (.fork initial deck) 14 f_cjjj 4 9992 2999 = true := by decide +kernel
theorem part_cjjk : scan (.fork initial deck) 14 f_cjjk 4 10992 3000 = true := by decide +kernel
theorem part_cjjl : scan (.fork initial deck) 14 f_cjjl 4 11992 3001 = true := by decide +kernel
theorem part_cjjm : scan (.fork initial deck) 14 f_cjjm 4 12992 3002 = true := by decide +kernel
theorem part_cjj : scan (.fork initial deck) 15 f_cjj 3 992 299 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjjd
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjjj
  · apply takeCell
    · decide +kernel
    · exact part_cjjk
  · apply takeCell
    · decide +kernel
    · exact part_cjjl
  · apply takeCell
    · decide +kernel
    · exact part_cjjm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cjk : scan (.fork initial deck) 15 f_cjk 3 1092 300 = true := by decide +kernel
theorem part_cjl : scan (.fork initial deck) 15 f_cjl 3 1192 301 = true := by decide +kernel
theorem part_cjm : scan (.fork initial deck) 15 f_cjm 3 1292 302 = true := by decide +kernel
theorem part_cjn : scan (.fork initial deck) 15 f_cjn 3 1392 303 = true := by decide +kernel
theorem part_cjoi : scan (.fork initial deck) 14 f_cjoi 4 9492 3048 = true := by decide +kernel
theorem part_cjoj : scan (.fork initial deck) 14 f_cjoj 4 10492 3049 = true := by decide +kernel
theorem part_cjok : scan (.fork initial deck) 14 f_cjok 4 11492 3050 = true := by decide +kernel
theorem part_cjom : scan (.fork initial deck) 14 f_cjom 4 13492 3052 = true := by decide +kernel
theorem part_cjon : scan (.fork initial deck) 14 f_cjon 4 14492 3053 = true := by decide +kernel
theorem part_cjoo : scan (.fork initial deck) 14 f_cjoo 4 15492 3054 = true := by decide +kernel
theorem part_cjoq : scan (.fork initial deck) 14 f_cjoq 4 17492 3056 = true := by decide +kernel
theorem part_cjor : scan (.fork initial deck) 14 f_cjor 4 18492 3057 = true := by decide +kernel
theorem part_cjo : scan (.fork initial deck) 15 f_cjo 3 1492 304 = true := by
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
    · exact part_cjoi
  · apply takeCell
    · decide +kernel
    · exact part_cjoj
  · apply takeCell
    · decide +kernel
    · exact part_cjok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjom
  · apply takeCell
    · decide +kernel
    · exact part_cjon
  · apply takeCell
    · decide +kernel
    · exact part_cjoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjoq
  · apply takeCell
    · decide +kernel
    · exact part_cjor
  · decide +kernel

theorem part_cjp : scan (.fork initial deck) 15 f_cjp 3 1592 305 = true := by decide +kernel
theorem part_cj : scan (.fork initial deck) 16 f_cj 2 92 29 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cja
  · apply takeCell
    · decide +kernel
    · exact part_cjb
  · apply takeCell
    · decide +kernel
    · exact part_cjc
  · apply takeCell
    · decide +kernel
    · exact part_cjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cjf
  · apply takeCell
    · decide +kernel
    · exact part_cjg
  · apply takeCell
    · decide +kernel
    · exact part_cjh
  · apply takeCell
    · decide +kernel
    · exact part_cji
  · apply takeCell
    · decide +kernel
    · exact part_cjj
  · apply takeCell
    · decide +kernel
    · exact part_cjk
  · apply takeCell
    · decide +kernel
    · exact part_cjl
  · apply takeCell
    · decide +kernel
    · exact part_cjm
  · apply takeCell
    · decide +kernel
    · exact part_cjn
  · apply takeCell
    · decide +kernel
    · exact part_cjo
  · apply takeCell
    · decide +kernel
    · exact part_cjp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cka : scan (.fork initial deck) 15 f_cka 3 102 300 = true := by decide +kernel
theorem part_ckc : scan (.fork initial deck) 15 f_ckc 3 302 302 = true := by decide +kernel
theorem part_ckh : scan (.fork initial deck) 15 f_ckh 3 802 307 = true := by decide +kernel
theorem part_cki : scan (.fork initial deck) 15 f_cki 3 902 308 = true := by decide +kernel
theorem part_ckj : scan (.fork initial deck) 15 f_ckj 3 1002 309 = true := by decide +kernel
theorem part_ckka : scan (.fork initial deck) 14 f_ckka 4 1102 3100 = true := by decide +kernel
theorem part_ckkb : scan (.fork initial deck) 14 f_ckkb 4 2102 3101 = true := by decide +kernel
theorem part_ckkc : scan (.fork initial deck) 14 f_ckkc 4 3102 3102 = true := by decide +kernel
theorem part_ckke : scan (.fork initial deck) 14 f_ckke 4 5102 3104 = true := by decide +kernel
theorem part_ckkg : scan (.fork initial deck) 14 f_ckkg 4 7102 3106 = true := by decide +kernel
theorem part_ckki : scan (.fork initial deck) 14 f_ckki 4 9102 3108 = true := by decide +kernel
theorem part_ckkk : scan (.fork initial deck) 14 f_ckkk 4 11102 3110 = true := by decide +kernel
theorem part_ckkm : scan (.fork initial deck) 14 f_ckkm 4 13102 3112 = true := by decide +kernel
theorem part_ckkn : scan (.fork initial deck) 14 f_ckkn 4 14102 3113 = true := by decide +kernel
theorem part_ckko : scan (.fork initial deck) 14 f_ckko 4 15102 3114 = true := by decide +kernel
theorem part_ckkp : scan (.fork initial deck) 14 f_ckkp 4 16102 3115 = true := by decide +kernel
theorem part_ckkq : scan (.fork initial deck) 14 f_ckkq 4 17102 3116 = true := by decide +kernel
theorem part_ckkr : scan (.fork initial deck) 14 f_ckkr 4 18102 3117 = true := by decide +kernel
theorem part_ckk : scan (.fork initial deck) 15 f_ckk 3 1102 310 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ckka
  · apply takeCell
    · decide +kernel
    · exact part_ckkb
  · apply takeCell
    · decide +kernel
    · exact part_ckkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckkg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckkm
  · apply takeCell
    · decide +kernel
    · exact part_ckkn
  · apply takeCell
    · decide +kernel
    · exact part_ckko
  · apply takeCell
    · decide +kernel
    · exact part_ckkp
  · apply takeCell
    · decide +kernel
    · exact part_ckkq
  · apply takeCell
    · decide +kernel
    · exact part_ckkr
  · decide +kernel

theorem part_ckl : scan (.fork initial deck) 15 f_ckl 3 1202 311 = true := by decide +kernel
theorem part_ckma : scan (.fork initial deck) 14 f_ckma 4 1302 3120 = true := by decide +kernel
theorem part_ckmc : scan (.fork initial deck) 14 f_ckmc 4 3302 3122 = true := by decide +kernel
theorem part_ckmd : scan (.fork initial deck) 14 f_ckmd 4 4302 3123 = true := by decide +kernel
theorem part_ckme : scan (.fork initial deck) 14 f_ckme 4 5302 3124 = true := by decide +kernel
theorem part_ckmf : scan (.fork initial deck) 14 f_ckmf 4 6302 3125 = true := by decide +kernel
theorem part_ckmi : scan (.fork initial deck) 14 f_ckmi 4 9302 3128 = true := by decide +kernel
theorem part_ckmj : scan (.fork initial deck) 14 f_ckmj 4 10302 3129 = true := by decide +kernel
theorem part_ckmkc : scan (.fork initial deck) 13 f_ckmkc 5 31302 31302 = true := by decide +kernel
theorem part_ckmkk : scan (.fork initial deck) 13 f_ckmkk 5 111302 31310 = true := by decide +kernel
theorem part_ckmkm : scan (.fork initial deck) 13 f_ckmkm 5 131302 31312 = true := by decide +kernel
theorem part_ckmk : scan (.fork initial deck) 14 f_ckmk 4 11302 3130 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckmkc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckmkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckmkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ckml : scan (.fork initial deck) 14 f_ckml 4 12302 3131 = true := by decide +kernel
theorem part_ckmm : scan (.fork initial deck) 14 f_ckmm 4 13302 3132 = true := by decide +kernel
theorem part_ckmn : scan (.fork initial deck) 14 f_ckmn 4 14302 3133 = true := by decide +kernel
theorem part_ckmo : scan (.fork initial deck) 14 f_ckmo 4 15302 3134 = true := by decide +kernel
theorem part_ckmq : scan (.fork initial deck) 14 f_ckmq 4 17302 3136 = true := by decide +kernel
theorem part_ckms : scan (.fork initial deck) 14 f_ckms 4 19302 3138 = true := by decide +kernel
theorem part_ckm : scan (.fork initial deck) 15 f_ckm 3 1302 312 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ckma
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckmc
  · apply takeCell
    · decide +kernel
    · exact part_ckmd
  · apply takeCell
    · decide +kernel
    · exact part_ckme
  · apply takeCell
    · decide +kernel
    · exact part_ckmf
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckmi
  · apply takeCell
    · decide +kernel
    · exact part_ckmj
  · apply takeCell
    · decide +kernel
    · exact part_ckmk
  · apply takeCell
    · decide +kernel
    · exact part_ckml
  · apply takeCell
    · decide +kernel
    · exact part_ckmm
  · apply takeCell
    · decide +kernel
    · exact part_ckmn
  · apply takeCell
    · decide +kernel
    · exact part_ckmo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckmq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckms

theorem part_cknb : scan (.fork initial deck) 14 f_cknb 4 2402 3131 = true := by decide +kernel
theorem part_cknd : scan (.fork initial deck) 14 f_cknd 4 4402 3133 = true := by decide +kernel
theorem part_ckne : scan (.fork initial deck) 14 f_ckne 4 5402 3134 = true := by decide +kernel
theorem part_cknf : scan (.fork initial deck) 14 f_cknf 4 6402 3135 = true := by decide +kernel
theorem part_cknh : scan (.fork initial deck) 14 f_cknh 4 8402 3137 = true := by decide +kernel
theorem part_cknj : scan (.fork initial deck) 14 f_cknj 4 10402 3139 = true := by decide +kernel
theorem part_cknl : scan (.fork initial deck) 14 f_cknl 4 12402 3141 = true := by decide +kernel
theorem part_cknn : scan (.fork initial deck) 14 f_cknn 4 14402 3143 = true := by decide +kernel
theorem part_ckn : scan (.fork initial deck) 15 f_ckn 3 1402 313 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cknb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cknd
  · apply takeCell
    · decide +kernel
    · exact part_ckne
  · apply takeCell
    · decide +kernel
    · exact part_cknf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cknh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cknj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cknl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cknn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ckof : scan (.fork initial deck) 14 f_ckof 4 6502 3145 = true := by decide +kernel
theorem part_ckog : scan (.fork initial deck) 14 f_ckog 4 7502 3146 = true := by decide +kernel
theorem part_ckoi : scan (.fork initial deck) 14 f_ckoi 4 9502 3148 = true := by decide +kernel
theorem part_ckoj : scan (.fork initial deck) 14 f_ckoj 4 10502 3149 = true := by decide +kernel
theorem part_ckoke : scan (.fork initial deck) 13 f_ckoke 5 51502 31504 = true := by decide +kernel
theorem part_ckokg : scan (.fork initial deck) 13 f_ckokg 5 71502 31506 = true := by decide +kernel
theorem part_ckoki : scan (.fork initial deck) 13 f_ckoki 5 91502 31508 = true := by decide +kernel
theorem part_ckokk : scan (.fork initial deck) 13 f_ckokk 5 111502 31510 = true := by decide +kernel
theorem part_ckokm : scan (.fork initial deck) 13 f_ckokm 5 131502 31512 = true := by decide +kernel
theorem part_ckoko : scan (.fork initial deck) 13 f_ckoko 5 151502 31514 = true := by decide +kernel
theorem part_ckok : scan (.fork initial deck) 14 f_ckok 4 11502 3150 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckoke
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckokg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckoki
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckokk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckokm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckoko
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_ckom : scan (.fork initial deck) 14 f_ckom 4 13502 3152 = true := by decide +kernel
theorem part_ckoo : scan (.fork initial deck) 14 f_ckoo 4 15502 3154 = true := by decide +kernel
theorem part_ckoq : scan (.fork initial deck) 14 f_ckoq 4 17502 3156 = true := by decide +kernel
theorem part_ckor : scan (.fork initial deck) 14 f_ckor 4 18502 3157 = true := by decide +kernel
theorem part_ckos : scan (.fork initial deck) 14 f_ckos 4 19502 3158 = true := by decide +kernel
theorem part_cko : scan (.fork initial deck) 15 f_cko 3 1502 314 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckof
  · apply takeCell
    · decide +kernel
    · exact part_ckog
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckoi
  · apply takeCell
    · decide +kernel
    · exact part_ckoj
  · apply takeCell
    · decide +kernel
    · exact part_ckok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckoq
  · apply takeCell
    · decide +kernel
    · exact part_ckor
  · apply takeCell
    · decide +kernel
    · exact part_ckos

theorem part_ckp : scan (.fork initial deck) 15 f_ckp 3 1602 315 = true := by decide +kernel
theorem part_ckqi : scan (.fork initial deck) 14 f_ckqi 4 9702 3168 = true := by decide +kernel
theorem part_ckqj : scan (.fork initial deck) 14 f_ckqj 4 10702 3169 = true := by decide +kernel
theorem part_ckqk : scan (.fork initial deck) 14 f_ckqk 4 11702 3170 = true := by decide +kernel
theorem part_ckqm : scan (.fork initial deck) 14 f_ckqm 4 13702 3172 = true := by decide +kernel
theorem part_ckqo : scan (.fork initial deck) 14 f_ckqo 4 15702 3174 = true := by decide +kernel
theorem part_ckqq : scan (.fork initial deck) 14 f_ckqq 4 17702 3176 = true := by decide +kernel
theorem part_ckqr : scan (.fork initial deck) 14 f_ckqr 4 18702 3177 = true := by decide +kernel
theorem part_ckq : scan (.fork initial deck) 15 f_ckq 3 1702 316 = true := by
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
    · exact part_ckqi
  · apply takeCell
    · decide +kernel
    · exact part_ckqj
  · apply takeCell
    · decide +kernel
    · exact part_ckqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckqq
  · apply takeCell
    · decide +kernel
    · exact part_ckqr
  · decide +kernel

theorem part_ckr : scan (.fork initial deck) 15 f_ckr 3 1802 317 = true := by decide +kernel
theorem part_cksg : scan (.fork initial deck) 14 f_cksg 4 7902 3186 = true := by decide +kernel
theorem part_cksi : scan (.fork initial deck) 14 f_cksi 4 9902 3188 = true := by decide +kernel
theorem part_cksj : scan (.fork initial deck) 14 f_cksj 4 10902 3189 = true := by decide +kernel
theorem part_cksk : scan (.fork initial deck) 14 f_cksk 4 11902 3190 = true := by decide +kernel
theorem part_cksl : scan (.fork initial deck) 14 f_cksl 4 12902 3191 = true := by decide +kernel
theorem part_cksm : scan (.fork initial deck) 14 f_cksm 4 13902 3192 = true := by decide +kernel
theorem part_ckso : scan (.fork initial deck) 14 f_ckso 4 15902 3194 = true := by decide +kernel
theorem part_cksq : scan (.fork initial deck) 14 f_cksq 4 17902 3196 = true := by decide +kernel
theorem part_cksr : scan (.fork initial deck) 14 f_cksr 4 18902 3197 = true := by decide +kernel
theorem part_cks : scan (.fork initial deck) 15 f_cks 3 1902 318 = true := by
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
    · exact part_cksg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cksi
  · apply takeCell
    · decide +kernel
    · exact part_cksj
  · apply takeCell
    · decide +kernel
    · exact part_cksk
  · apply takeCell
    · decide +kernel
    · exact part_cksl
  · apply takeCell
    · decide +kernel
    · exact part_cksm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cksq
  · apply takeCell
    · decide +kernel
    · exact part_cksr
  · decide +kernel

theorem part_ck : scan (.fork initial deck) 16 f_ck 2 102 30 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_ckh
  · apply takeCell
    · decide +kernel
    · exact part_cki
  · apply takeCell
    · decide +kernel
    · exact part_ckj
  · apply takeCell
    · decide +kernel
    · exact part_ckk
  · apply takeCell
    · decide +kernel
    · exact part_ckl
  · apply takeCell
    · decide +kernel
    · exact part_ckm
  · apply takeCell
    · decide +kernel
    · exact part_ckn
  · apply takeCell
    · decide +kernel
    · exact part_cko
  · apply takeCell
    · decide +kernel
    · exact part_ckp
  · apply takeCell
    · decide +kernel
    · exact part_ckq
  · apply takeCell
    · decide +kernel
    · exact part_ckr
  · apply takeCell
    · decide +kernel
    · exact part_cks

theorem part_cla : scan (.fork initial deck) 15 f_cla 3 112 310 = true := by decide +kernel
theorem part_clbb : scan (.fork initial deck) 14 f_clbb 4 1212 3111 = true := by decide +kernel
theorem part_clbc : scan (.fork initial deck) 14 f_clbc 4 2212 3112 = true := by decide +kernel
theorem part_clbd : scan (.fork initial deck) 14 f_clbd 4 3212 3113 = true := by decide +kernel
theorem part_clbe : scan (.fork initial deck) 14 f_clbe 4 4212 3114 = true := by decide +kernel
theorem part_clbg : scan (.fork initial deck) 14 f_clbg 4 6212 3116 = true := by decide +kernel
theorem part_clbi : scan (.fork initial deck) 14 f_clbi 4 8212 3118 = true := by decide +kernel
theorem part_clbk : scan (.fork initial deck) 14 f_clbk 4 10212 3120 = true := by decide +kernel
theorem part_clbm : scan (.fork initial deck) 14 f_clbm 4 12212 3122 = true := by decide +kernel
theorem part_clbn : scan (.fork initial deck) 14 f_clbn 4 13212 3123 = true := by decide +kernel
theorem part_clb : scan (.fork initial deck) 15 f_clb 3 212 311 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clbb
  · apply takeCell
    · decide +kernel
    · exact part_clbc
  · apply takeCell
    · decide +kernel
    · exact part_clbd
  · apply takeCell
    · decide +kernel
    · exact part_clbe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clbg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clbi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clbm
  · apply takeCell
    · decide +kernel
    · exact part_clbn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_clcj : scan (.fork initial deck) 14 f_clcj 4 9312 3129 = true := by decide +kernel
theorem part_clcp : scan (.fork initial deck) 14 f_clcp 4 15312 3135 = true := by decide +kernel
theorem part_clcr : scan (.fork initial deck) 14 f_clcr 4 17312 3137 = true := by decide +kernel
theorem part_clc : scan (.fork initial deck) 15 f_clc 3 312 312 = true := by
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
    · exact part_clcj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clcp
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clcr
  · decide +kernel

theorem part_clda : scan (.fork initial deck) 14 f_clda 4 412 3130 = true := by decide +kernel
theorem part_cldb : scan (.fork initial deck) 14 f_cldb 4 1412 3131 = true := by decide +kernel
theorem part_cldc : scan (.fork initial deck) 14 f_cldc 4 2412 3132 = true := by decide +kernel
theorem part_cldd : scan (.fork initial deck) 14 f_cldd 4 3412 3133 = true := by decide +kernel
theorem part_clde : scan (.fork initial deck) 14 f_clde 4 4412 3134 = true := by decide +kernel
theorem part_cldf : scan (.fork initial deck) 14 f_cldf 4 5412 3135 = true := by decide +kernel
theorem part_cldg : scan (.fork initial deck) 14 f_cldg 4 6412 3136 = true := by decide +kernel
theorem part_cldh : scan (.fork initial deck) 14 f_cldh 4 7412 3137 = true := by decide +kernel
theorem part_cldi : scan (.fork initial deck) 14 f_cldi 4 8412 3138 = true := by decide +kernel
theorem part_cldk : scan (.fork initial deck) 14 f_cldk 4 10412 3140 = true := by decide +kernel
theorem part_cldl : scan (.fork initial deck) 14 f_cldl 4 11412 3141 = true := by decide +kernel
theorem part_cldm : scan (.fork initial deck) 14 f_cldm 4 12412 3142 = true := by decide +kernel
theorem part_cldo : scan (.fork initial deck) 14 f_cldo 4 14412 3144 = true := by decide +kernel
theorem part_cldp : scan (.fork initial deck) 14 f_cldp 4 15412 3145 = true := by decide +kernel
theorem part_cld : scan (.fork initial deck) 15 f_cld 3 412 313 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_clda
  · apply takeCell
    · decide +kernel
    · exact part_cldb
  · apply takeCell
    · decide +kernel
    · exact part_cldc
  · apply takeCell
    · decide +kernel
    · exact part_cldd
  · apply takeCell
    · decide +kernel
    · exact part_clde
  · apply takeCell
    · decide +kernel
    · exact part_cldf
  · apply takeCell
    · decide +kernel
    · exact part_cldg
  · apply takeCell
    · decide +kernel
    · exact part_cldh
  · apply takeCell
    · decide +kernel
    · exact part_cldi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cldk
  · apply takeCell
    · decide +kernel
    · exact part_cldl
  · apply takeCell
    · decide +kernel
    · exact part_cldm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cldo
  · apply takeCell
    · decide +kernel
    · exact part_cldp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_clej : scan (.fork initial deck) 14 f_clej 4 9512 3149 = true := by decide +kernel
theorem part_cleq : scan (.fork initial deck) 14 f_cleq 4 16512 3156 = true := by decide +kernel
theorem part_cler : scan (.fork initial deck) 14 f_cler 4 17512 3157 = true := by decide +kernel
theorem part_cles : scan (.fork initial deck) 14 f_cles 4 18512 3158 = true := by decide +kernel
theorem part_cle : scan (.fork initial deck) 15 f_cle 3 512 314 = true := by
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
    · exact part_clej
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cleq
  · apply takeCell
    · decide +kernel
    · exact part_cler
  · apply takeCell
    · decide +kernel
    · exact part_cles

theorem part_clfb : scan (.fork initial deck) 14 f_clfb 4 1612 3151 = true := by decide +kernel
theorem part_clfc : scan (.fork initial deck) 14 f_clfc 4 2612 3152 = true := by decide +kernel
theorem part_clfd : scan (.fork initial deck) 14 f_clfd 4 3612 3153 = true := by decide +kernel
theorem part_clfe : scan (.fork initial deck) 14 f_clfe 4 4612 3154 = true := by decide +kernel
theorem part_clff : scan (.fork initial deck) 14 f_clff 4 5612 3155 = true := by decide +kernel
theorem part_clfg : scan (.fork initial deck) 14 f_clfg 4 6612 3156 = true := by decide +kernel
theorem part_clfh : scan (.fork initial deck) 14 f_clfh 4 7612 3157 = true := by decide +kernel
theorem part_clfi : scan (.fork initial deck) 14 f_clfi 4 8612 3158 = true := by decide +kernel
theorem part_clfk : scan (.fork initial deck) 14 f_clfk 4 10612 3160 = true := by decide +kernel
theorem part_clfm : scan (.fork initial deck) 14 f_clfm 4 12612 3162 = true := by decide +kernel
theorem part_clfo : scan (.fork initial deck) 14 f_clfo 4 14612 3164 = true := by decide +kernel
theorem part_clf : scan (.fork initial deck) 15 f_clf 3 612 315 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clfb
  · apply takeCell
    · decide +kernel
    · exact part_clfc
  · apply takeCell
    · decide +kernel
    · exact part_clfd
  · apply takeCell
    · decide +kernel
    · exact part_clfe
  · apply takeCell
    · decide +kernel
    · exact part_clff
  · apply takeCell
    · decide +kernel
    · exact part_clfg
  · apply takeCell
    · decide +kernel
    · exact part_clfh
  · apply takeCell
    · decide +kernel
    · exact part_clfi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clfk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clfm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_clhg : scan (.fork initial deck) 14 f_clhg 4 6812 3176 = true := by decide +kernel
theorem part_clhh : scan (.fork initial deck) 14 f_clhh 4 7812 3177 = true := by decide +kernel
theorem part_clhi : scan (.fork initial deck) 14 f_clhi 4 8812 3178 = true := by decide +kernel
theorem part_clhj : scan (.fork initial deck) 14 f_clhj 4 9812 3179 = true := by decide +kernel
theorem part_clhk : scan (.fork initial deck) 14 f_clhk 4 10812 3180 = true := by decide +kernel
theorem part_clhl : scan (.fork initial deck) 14 f_clhl 4 11812 3181 = true := by decide +kernel
theorem part_clhm : scan (.fork initial deck) 14 f_clhm 4 12812 3182 = true := by decide +kernel
theorem part_clhn : scan (.fork initial deck) 14 f_clhn 4 13812 3183 = true := by decide +kernel
theorem part_clho : scan (.fork initial deck) 14 f_clho 4 14812 3184 = true := by decide +kernel
theorem part_clhq : scan (.fork initial deck) 14 f_clhq 4 16812 3186 = true := by decide +kernel
theorem part_clhs : scan (.fork initial deck) 14 f_clhs 4 18812 3188 = true := by decide +kernel
theorem part_clh : scan (.fork initial deck) 15 f_clh 3 812 317 = true := by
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
    · exact part_clhg
  · apply takeCell
    · decide +kernel
    · exact part_clhh
  · apply takeCell
    · decide +kernel
    · exact part_clhi
  · apply takeCell
    · decide +kernel
    · exact part_clhj
  · apply takeCell
    · decide +kernel
    · exact part_clhk
  · apply takeCell
    · decide +kernel
    · exact part_clhl
  · apply takeCell
    · decide +kernel
    · exact part_clhm
  · apply takeCell
    · decide +kernel
    · exact part_clhn
  · apply takeCell
    · decide +kernel
    · exact part_clho
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clhq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clhs

theorem part_cli : scan (.fork initial deck) 15 f_cli 3 912 318 = true := by decide +kernel
theorem part_clja : scan (.fork initial deck) 14 f_clja 4 1012 3190 = true := by decide +kernel
theorem part_cljb : scan (.fork initial deck) 14 f_cljb 4 2012 3191 = true := by decide +kernel
theorem part_cljc : scan (.fork initial deck) 14 f_cljc 4 3012 3192 = true := by decide +kernel
theorem part_cljd : scan (.fork initial deck) 14 f_cljd 4 4012 3193 = true := by decide +kernel
theorem part_cljf : scan (.fork initial deck) 14 f_cljf 4 6012 3195 = true := by decide +kernel
theorem part_cljg : scan (.fork initial deck) 14 f_cljg 4 7012 3196 = true := by decide +kernel
theorem part_cljh : scan (.fork initial deck) 14 f_cljh 4 8012 3197 = true := by decide +kernel
theorem part_cljj : scan (.fork initial deck) 14 f_cljj 4 10012 3199 = true := by decide +kernel
theorem part_cljk : scan (.fork initial deck) 14 f_cljk 4 11012 3200 = true := by decide +kernel
theorem part_clj : scan (.fork initial deck) 15 f_clj 3 1012 319 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_clja
  · apply takeCell
    · decide +kernel
    · exact part_cljb
  · apply takeCell
    · decide +kernel
    · exact part_cljc
  · apply takeCell
    · decide +kernel
    · exact part_cljd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cljf
  · apply takeCell
    · decide +kernel
    · exact part_cljg
  · apply takeCell
    · decide +kernel
    · exact part_cljh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cljj
  · apply takeCell
    · decide +kernel
    · exact part_cljk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cl : scan (.fork initial deck) 16 f_cl 2 112 31 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cla
  · apply takeCell
    · decide +kernel
    · exact part_clb
  · apply takeCell
    · decide +kernel
    · exact part_clc
  · apply takeCell
    · decide +kernel
    · exact part_cld
  · apply takeCell
    · decide +kernel
    · exact part_cle
  · apply takeCell
    · decide +kernel
    · exact part_clf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_clh
  · apply takeCell
    · decide +kernel
    · exact part_cli
  · apply takeCell
    · decide +kernel
    · exact part_clj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cma : scan (.fork initial deck) 15 f_cma 3 122 320 = true := by decide +kernel
theorem part_cmc : scan (.fork initial deck) 15 f_cmc 3 322 322 = true := by decide +kernel
theorem part_cme : scan (.fork initial deck) 15 f_cme 3 522 324 = true := by decide +kernel
theorem part_cmg : scan (.fork initial deck) 15 f_cmg 3 722 326 = true := by decide +kernel
theorem part_cmj : scan (.fork initial deck) 15 f_cmj 3 1022 329 = true := by decide +kernel
theorem part_cmka : scan (.fork initial deck) 14 f_cmka 4 1122 3300 = true := by decide +kernel
theorem part_cmkc : scan (.fork initial deck) 14 f_cmkc 4 3122 3302 = true := by decide +kernel
theorem part_cmke : scan (.fork initial deck) 14 f_cmke 4 5122 3304 = true := by decide +kernel
theorem part_cmkf : scan (.fork initial deck) 14 f_cmkf 4 6122 3305 = true := by decide +kernel
theorem part_cmkg : scan (.fork initial deck) 14 f_cmkg 4 7122 3306 = true := by decide +kernel
theorem part_cmkk : scan (.fork initial deck) 14 f_cmkk 4 11122 3310 = true := by decide +kernel
theorem part_cmkm : scan (.fork initial deck) 14 f_cmkm 4 13122 3312 = true := by decide +kernel
theorem part_cmk : scan (.fork initial deck) 15 f_cmk 3 1122 330 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cmka
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmkc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmke
  · apply takeCell
    · decide +kernel
    · exact part_cmkf
  · apply takeCell
    · decide +kernel
    · exact part_cmkg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmkk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cml : scan (.fork initial deck) 15 f_cml 3 1222 331 = true := by decide +kernel
theorem part_cmmc : scan (.fork initial deck) 14 f_cmmc 4 3322 3322 = true := by decide +kernel
theorem part_cmme : scan (.fork initial deck) 14 f_cmme 4 5322 3324 = true := by decide +kernel
theorem part_cmmi : scan (.fork initial deck) 14 f_cmmi 4 9322 3328 = true := by decide +kernel
theorem part_cmmj : scan (.fork initial deck) 14 f_cmmj 4 10322 3329 = true := by decide +kernel
theorem part_cmmk : scan (.fork initial deck) 14 f_cmmk 4 11322 3330 = true := by decide +kernel
theorem part_cmml : scan (.fork initial deck) 14 f_cmml 4 12322 3331 = true := by decide +kernel
theorem part_cmmm : scan (.fork initial deck) 14 f_cmmm 4 13322 3332 = true := by decide +kernel
theorem part_cmmn : scan (.fork initial deck) 14 f_cmmn 4 14322 3333 = true := by decide +kernel
theorem part_cmmo : scan (.fork initial deck) 14 f_cmmo 4 15322 3334 = true := by decide +kernel
theorem part_cmmp : scan (.fork initial deck) 14 f_cmmp 4 16322 3335 = true := by decide +kernel
theorem part_cmmq : scan (.fork initial deck) 14 f_cmmq 4 17322 3336 = true := by decide +kernel
theorem part_cmm : scan (.fork initial deck) 15 f_cmm 3 1322 332 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmme
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmmi
  · apply takeCell
    · decide +kernel
    · exact part_cmmj
  · apply takeCell
    · decide +kernel
    · exact part_cmmk
  · apply takeCell
    · decide +kernel
    · exact part_cmml
  · apply takeCell
    · decide +kernel
    · exact part_cmmm
  · apply takeCell
    · decide +kernel
    · exact part_cmmn
  · apply takeCell
    · decide +kernel
    · exact part_cmmo
  · apply takeCell
    · decide +kernel
    · exact part_cmmp
  · apply takeCell
    · decide +kernel
    · exact part_cmmq
  · decide +kernel
  · decide +kernel

theorem part_cmn : scan (.fork initial deck) 15 f_cmn 3 1422 333 = true := by decide +kernel
theorem part_cmoc : scan (.fork initial deck) 14 f_cmoc 4 3522 3342 = true := by decide +kernel
theorem part_cmod : scan (.fork initial deck) 14 f_cmod 4 4522 3343 = true := by decide +kernel
theorem part_cmoe : scan (.fork initial deck) 14 f_cmoe 4 5522 3344 = true := by decide +kernel
theorem part_cmog : scan (.fork initial deck) 14 f_cmog 4 7522 3346 = true := by decide +kernel
theorem part_cmoi : scan (.fork initial deck) 14 f_cmoi 4 9522 3348 = true := by decide +kernel
theorem part_cmok : scan (.fork initial deck) 14 f_cmok 4 11522 3350 = true := by decide +kernel
theorem part_cmom : scan (.fork initial deck) 14 f_cmom 4 13522 3352 = true := by decide +kernel
theorem part_cmoo : scan (.fork initial deck) 14 f_cmoo 4 15522 3354 = true := by decide +kernel
theorem part_cmoq : scan (.fork initial deck) 14 f_cmoq 4 17522 3356 = true := by decide +kernel
theorem part_cmor : scan (.fork initial deck) 14 f_cmor 4 18522 3357 = true := by decide +kernel
theorem part_cmos : scan (.fork initial deck) 14 f_cmos 4 19522 3358 = true := by decide +kernel
theorem part_cmo : scan (.fork initial deck) 15 f_cmo 3 1522 334 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmoc
  · apply takeCell
    · decide +kernel
    · exact part_cmod
  · apply takeCell
    · decide +kernel
    · exact part_cmoe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmog
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmoi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmok
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmoo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmoq
  · apply takeCell
    · decide +kernel
    · exact part_cmor
  · apply takeCell
    · decide +kernel
    · exact part_cmos

theorem part_cmp : scan (.fork initial deck) 15 f_cmp 3 1622 335 = true := by decide +kernel
theorem part_cmqg : scan (.fork initial deck) 14 f_cmqg 4 7722 3366 = true := by decide +kernel
theorem part_cmqig : scan (.fork initial deck) 13 f_cmqig 5 69722 33686 = true := by decide +kernel
theorem part_cmqii : scan (.fork initial deck) 13 f_cmqii 5 89722 33688 = true := by decide +kernel
theorem part_cmqij : scan (.fork initial deck) 13 f_cmqij 5 99722 33689 = true := by decide +kernel
theorem part_cmqio : scan (.fork initial deck) 13 f_cmqio 5 149722 33694 = true := by decide +kernel
theorem part_cmqi : scan (.fork initial deck) 14 f_cmqi 4 9722 3368 = true := by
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
    · exact part_cmqig
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqii
  · apply takeCell
    · decide +kernel
    · exact part_cmqij
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqio
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cmqj : scan (.fork initial deck) 14 f_cmqj 4 10722 3369 = true := by decide +kernel
theorem part_cmqk : scan (.fork initial deck) 14 f_cmqk 4 11722 3370 = true := by decide +kernel
theorem part_cmqm : scan (.fork initial deck) 14 f_cmqm 4 13722 3372 = true := by decide +kernel
theorem part_cmqn : scan (.fork initial deck) 14 f_cmqn 4 14722 3373 = true := by decide +kernel
theorem part_cmqo : scan (.fork initial deck) 14 f_cmqo 4 15722 3374 = true := by decide +kernel
theorem part_cmqqm : scan (.fork initial deck) 13 f_cmqqm 5 137722 33772 = true := by decide +kernel
theorem part_cmqqo : scan (.fork initial deck) 13 f_cmqqo 5 157722 33774 = true := by decide +kernel
theorem part_cmqqq : scan (.fork initial deck) 13 f_cmqqq 5 177722 33776 = true := by decide +kernel
theorem part_cmqqr : scan (.fork initial deck) 13 f_cmqqr 5 187722 33777 = true := by decide +kernel
theorem part_cmqq : scan (.fork initial deck) 14 f_cmqq 4 17722 3376 = true := by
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
    · exact part_cmqqm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqqq
  · apply takeCell
    · decide +kernel
    · exact part_cmqqr
  · decide +kernel

theorem part_cmqr : scan (.fork initial deck) 14 f_cmqr 4 18722 3377 = true := by decide +kernel
theorem part_cmqs : scan (.fork initial deck) 14 f_cmqs 4 19722 3378 = true := by decide +kernel
theorem part_cmq : scan (.fork initial deck) 15 f_cmq 3 1722 336 = true := by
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
    · exact part_cmqg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqi
  · apply takeCell
    · decide +kernel
    · exact part_cmqj
  · apply takeCell
    · decide +kernel
    · exact part_cmqk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqm
  · apply takeCell
    · decide +kernel
    · exact part_cmqn
  · apply takeCell
    · decide +kernel
    · exact part_cmqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmqq
  · apply takeCell
    · decide +kernel
    · exact part_cmqr
  · apply takeCell
    · decide +kernel
    · exact part_cmqs

theorem part_cmrbb : scan (.fork initial deck) 13 f_cmrbb 5 12822 33711 = true := by decide +kernel
theorem part_cmrbe : scan (.fork initial deck) 13 f_cmrbe 5 42822 33714 = true := by decide +kernel
theorem part_cmrbh : scan (.fork initial deck) 13 f_cmrbh 5 72822 33717 = true := by decide +kernel
theorem part_cmrbj : scan (.fork initial deck) 13 f_cmrbj 5 92822 33719 = true := by decide +kernel
theorem part_cmrbk : scan (.fork initial deck) 13 f_cmrbk 5 102822 33720 = true := by decide +kernel
theorem part_cmrbm : scan (.fork initial deck) 13 f_cmrbm 5 122822 33722 = true := by decide +kernel
theorem part_cmrb : scan (.fork initial deck) 14 f_cmrb 4 2822 3371 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrbb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrbe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrbj
  · apply takeCell
    · decide +kernel
    · exact part_cmrbk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrbm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cmrd : scan (.fork initial deck) 14 f_cmrd 4 4822 3373 = true := by decide +kernel
theorem part_cmrf : scan (.fork initial deck) 14 f_cmrf 4 6822 3375 = true := by decide +kernel
theorem part_cmrj : scan (.fork initial deck) 14 f_cmrj 4 10822 3379 = true := by decide +kernel
theorem part_cmr : scan (.fork initial deck) 15 f_cmr 3 1822 337 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmrj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cmsh : scan (.fork initial deck) 14 f_cmsh 4 8922 3387 = true := by decide +kernel
theorem part_cmsi : scan (.fork initial deck) 14 f_cmsi 4 9922 3388 = true := by decide +kernel
theorem part_cmsk : scan (.fork initial deck) 14 f_cmsk 4 11922 3390 = true := by decide +kernel
theorem part_cmsl : scan (.fork initial deck) 14 f_cmsl 4 12922 3391 = true := by decide +kernel
theorem part_cmsm : scan (.fork initial deck) 14 f_cmsm 4 13922 3392 = true := by decide +kernel
theorem part_cmso : scan (.fork initial deck) 14 f_cmso 4 15922 3394 = true := by decide +kernel
theorem part_cmsq : scan (.fork initial deck) 14 f_cmsq 4 17922 3396 = true := by decide +kernel
theorem part_cmss : scan (.fork initial deck) 14 f_cmss 4 19922 3398 = true := by decide +kernel
theorem part_cms : scan (.fork initial deck) 15 f_cms 3 1922 338 = true := by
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
    · exact part_cmsh
  · apply takeCell
    · decide +kernel
    · exact part_cmsi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmsk
  · apply takeCell
    · decide +kernel
    · exact part_cmsl
  · apply takeCell
    · decide +kernel
    · exact part_cmsm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmso
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmsq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmss

theorem part_cm : scan (.fork initial deck) 16 f_cm 2 122 32 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cma
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cme
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cmj
  · apply takeCell
    · decide +kernel
    · exact part_cmk
  · apply takeCell
    · decide +kernel
    · exact part_cml
  · apply takeCell
    · decide +kernel
    · exact part_cmm
  · apply takeCell
    · decide +kernel
    · exact part_cmn
  · apply takeCell
    · decide +kernel
    · exact part_cmo
  · apply takeCell
    · decide +kernel
    · exact part_cmp
  · apply takeCell
    · decide +kernel
    · exact part_cmq
  · apply takeCell
    · decide +kernel
    · exact part_cmr
  · apply takeCell
    · decide +kernel
    · exact part_cms

theorem part_cnaj : scan (.fork initial deck) 14 f_cnaj 4 9132 3309 = true := by decide +kernel
theorem part_cnak : scan (.fork initial deck) 14 f_cnak 4 10132 3310 = true := by decide +kernel
theorem part_cnal : scan (.fork initial deck) 14 f_cnal 4 11132 3311 = true := by decide +kernel
theorem part_cnam : scan (.fork initial deck) 14 f_cnam 4 12132 3312 = true := by decide +kernel
theorem part_cnan : scan (.fork initial deck) 14 f_cnan 4 13132 3313 = true := by decide +kernel
theorem part_cnao : scan (.fork initial deck) 14 f_cnao 4 14132 3314 = true := by decide +kernel
theorem part_cna : scan (.fork initial deck) 15 f_cna 3 132 330 = true := by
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
    · exact part_cnaj
  · apply takeCell
    · decide +kernel
    · exact part_cnak
  · apply takeCell
    · decide +kernel
    · exact part_cnal
  · apply takeCell
    · decide +kernel
    · exact part_cnam
  · apply takeCell
    · decide +kernel
    · exact part_cnan
  · apply takeCell
    · decide +kernel
    · exact part_cnao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cnba : scan (.fork initial deck) 14 f_cnba 4 232 3310 = true := by decide +kernel
theorem part_cnbc : scan (.fork initial deck) 14 f_cnbc 4 2232 3312 = true := by decide +kernel
theorem part_cnbe : scan (.fork initial deck) 14 f_cnbe 4 4232 3314 = true := by decide +kernel
theorem part_cnbh : scan (.fork initial deck) 14 f_cnbh 4 7232 3317 = true := by decide +kernel
theorem part_cnbj : scan (.fork initial deck) 14 f_cnbj 4 9232 3319 = true := by decide +kernel
theorem part_cnbk : scan (.fork initial deck) 14 f_cnbk 4 10232 3320 = true := by decide +kernel
theorem part_cnb : scan (.fork initial deck) 15 f_cnb 3 232 331 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cnba
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnbc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnbe
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnbh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnbj
  · apply takeCell
    · decide +kernel
    · exact part_cnbk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cncj : scan (.fork initial deck) 14 f_cncj 4 9332 3329 = true := by decide +kernel
theorem part_cncm : scan (.fork initial deck) 14 f_cncm 4 12332 3332 = true := by decide +kernel
theorem part_cncn : scan (.fork initial deck) 14 f_cncn 4 13332 3333 = true := by decide +kernel
theorem part_cnco : scan (.fork initial deck) 14 f_cnco 4 14332 3334 = true := by decide +kernel
theorem part_cncp : scan (.fork initial deck) 14 f_cncp 4 15332 3335 = true := by decide +kernel
theorem part_cncq : scan (.fork initial deck) 14 f_cncq 4 16332 3336 = true := by decide +kernel
theorem part_cncr : scan (.fork initial deck) 14 f_cncr 4 17332 3337 = true := by decide +kernel
theorem part_cnc : scan (.fork initial deck) 15 f_cnc 3 332 332 = true := by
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
    · exact part_cncj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cncm
  · apply takeCell
    · decide +kernel
    · exact part_cncn
  · apply takeCell
    · decide +kernel
    · exact part_cnco
  · apply takeCell
    · decide +kernel
    · exact part_cncp
  · apply takeCell
    · decide +kernel
    · exact part_cncq
  · apply takeCell
    · decide +kernel
    · exact part_cncr
  · decide +kernel

theorem part_cndb : scan (.fork initial deck) 14 f_cndb 4 1432 3331 = true := by decide +kernel
theorem part_cndc : scan (.fork initial deck) 14 f_cndc 4 2432 3332 = true := by decide +kernel
theorem part_cndf : scan (.fork initial deck) 14 f_cndf 4 5432 3335 = true := by decide +kernel
theorem part_cndk : scan (.fork initial deck) 14 f_cndk 4 10432 3340 = true := by decide +kernel
theorem part_cndn : scan (.fork initial deck) 14 f_cndn 4 13432 3343 = true := by decide +kernel
theorem part_cnd : scan (.fork initial deck) 15 f_cnd 3 432 333 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cndb
  · apply takeCell
    · decide +kernel
    · exact part_cndc
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cndf
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cndk
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cndn
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cne : scan (.fork initial deck) 15 f_cne 3 532 334 = true := by decide +kernel
theorem part_cnfc : scan (.fork initial deck) 14 f_cnfc 4 2632 3352 = true := by decide +kernel
theorem part_cnfe : scan (.fork initial deck) 14 f_cnfe 4 4632 3354 = true := by decide +kernel
theorem part_cnff : scan (.fork initial deck) 14 f_cnff 4 5632 3355 = true := by decide +kernel
theorem part_cnfg : scan (.fork initial deck) 14 f_cnfg 4 6632 3356 = true := by decide +kernel
theorem part_cnfi : scan (.fork initial deck) 14 f_cnfi 4 8632 3358 = true := by decide +kernel
theorem part_cnfk : scan (.fork initial deck) 14 f_cnfk 4 10632 3360 = true := by decide +kernel
theorem part_cnfm : scan (.fork initial deck) 14 f_cnfm 4 12632 3362 = true := by decide +kernel
theorem part_cnfo : scan (.fork initial deck) 14 f_cnfo 4 14632 3364 = true := by decide +kernel
theorem part_cnf : scan (.fork initial deck) 15 f_cnf 3 632 335 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnfc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnfe
  · apply takeCell
    · decide +kernel
    · exact part_cnff
  · apply takeCell
    · decide +kernel
    · exact part_cnfg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnfi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnfk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnfm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnfo
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cng : scan (.fork initial deck) 15 f_cng 3 732 336 = true := by decide +kernel
theorem part_cnha : scan (.fork initial deck) 14 f_cnha 4 832 3370 = true := by decide +kernel
theorem part_cnhb : scan (.fork initial deck) 14 f_cnhb 4 1832 3371 = true := by decide +kernel
theorem part_cnhc : scan (.fork initial deck) 14 f_cnhc 4 2832 3372 = true := by decide +kernel
theorem part_cnhd : scan (.fork initial deck) 14 f_cnhd 4 3832 3373 = true := by decide +kernel
theorem part_cnhf : scan (.fork initial deck) 14 f_cnhf 4 5832 3375 = true := by decide +kernel
theorem part_cnhh : scan (.fork initial deck) 14 f_cnhh 4 7832 3377 = true := by decide +kernel
theorem part_cnhi : scan (.fork initial deck) 14 f_cnhi 4 8832 3378 = true := by decide +kernel
theorem part_cnhj : scan (.fork initial deck) 14 f_cnhj 4 9832 3379 = true := by decide +kernel
theorem part_cnhk : scan (.fork initial deck) 14 f_cnhk 4 10832 3380 = true := by decide +kernel
theorem part_cnhm : scan (.fork initial deck) 14 f_cnhm 4 12832 3382 = true := by decide +kernel
theorem part_cnho : scan (.fork initial deck) 14 f_cnho 4 14832 3384 = true := by decide +kernel
theorem part_cnh : scan (.fork initial deck) 15 f_cnh 3 832 337 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cnha
  · apply takeCell
    · decide +kernel
    · exact part_cnhb
  · apply takeCell
    · decide +kernel
    · exact part_cnhc
  · apply takeCell
    · decide +kernel
    · exact part_cnhd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnhf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnhh
  · apply takeCell
    · decide +kernel
    · exact part_cnhi
  · apply takeCell
    · decide +kernel
    · exact part_cnhj
  · apply takeCell
    · decide +kernel
    · exact part_cnhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnhm
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnho
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cnja : scan (.fork initial deck) 14 f_cnja 4 1032 3390 = true := by decide +kernel
theorem part_cnjb : scan (.fork initial deck) 14 f_cnjb 4 2032 3391 = true := by decide +kernel
theorem part_cnjc : scan (.fork initial deck) 14 f_cnjc 4 3032 3392 = true := by decide +kernel
theorem part_cnjd : scan (.fork initial deck) 14 f_cnjd 4 4032 3393 = true := by decide +kernel
theorem part_cnjf : scan (.fork initial deck) 14 f_cnjf 4 6032 3395 = true := by decide +kernel
theorem part_cnjh : scan (.fork initial deck) 14 f_cnjh 4 8032 3397 = true := by decide +kernel
theorem part_cnji : scan (.fork initial deck) 14 f_cnji 4 9032 3398 = true := by decide +kernel
theorem part_cnjj : scan (.fork initial deck) 14 f_cnjj 4 10032 3399 = true := by decide +kernel
theorem part_cnjk : scan (.fork initial deck) 14 f_cnjk 4 11032 3400 = true := by decide +kernel
theorem part_cnjl : scan (.fork initial deck) 14 f_cnjl 4 12032 3401 = true := by decide +kernel
theorem part_cnjm : scan (.fork initial deck) 14 f_cnjm 4 13032 3402 = true := by decide +kernel
theorem part_cnjn : scan (.fork initial deck) 14 f_cnjn 4 14032 3403 = true := by decide +kernel
theorem part_cnjo : scan (.fork initial deck) 14 f_cnjo 4 15032 3404 = true := by decide +kernel
theorem part_cnjp : scan (.fork initial deck) 14 f_cnjp 4 16032 3405 = true := by decide +kernel
theorem part_cnjq : scan (.fork initial deck) 14 f_cnjq 4 17032 3406 = true := by decide +kernel
theorem part_cnjs : scan (.fork initial deck) 14 f_cnjs 4 19032 3408 = true := by decide +kernel
theorem part_cnj : scan (.fork initial deck) 15 f_cnj 3 1032 339 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cnja
  · apply takeCell
    · decide +kernel
    · exact part_cnjb
  · apply takeCell
    · decide +kernel
    · exact part_cnjc
  · apply takeCell
    · decide +kernel
    · exact part_cnjd
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnjf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnjh
  · apply takeCell
    · decide +kernel
    · exact part_cnji
  · apply takeCell
    · decide +kernel
    · exact part_cnjj
  · apply takeCell
    · decide +kernel
    · exact part_cnjk
  · apply takeCell
    · decide +kernel
    · exact part_cnjl
  · apply takeCell
    · decide +kernel
    · exact part_cnjm
  · apply takeCell
    · decide +kernel
    · exact part_cnjn
  · apply takeCell
    · decide +kernel
    · exact part_cnjo
  · apply takeCell
    · decide +kernel
    · exact part_cnjp
  · apply takeCell
    · decide +kernel
    · exact part_cnjq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnjs

theorem part_cnkb : scan (.fork initial deck) 14 f_cnkb 4 2132 3401 = true := by decide +kernel
theorem part_cnkd : scan (.fork initial deck) 14 f_cnkd 4 4132 3403 = true := by decide +kernel
theorem part_cnke : scan (.fork initial deck) 14 f_cnke 4 5132 3404 = true := by decide +kernel
theorem part_cnkj : scan (.fork initial deck) 14 f_cnkj 4 10132 3409 = true := by decide +kernel
theorem part_cnkm : scan (.fork initial deck) 14 f_cnkm 4 13132 3412 = true := by decide +kernel
theorem part_cnkq : scan (.fork initial deck) 14 f_cnkq 4 17132 3416 = true := by decide +kernel
theorem part_cnk : scan (.fork initial deck) 15 f_cnk 3 1132 340 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnkb
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnkd
  · apply takeCell
    · decide +kernel
    · exact part_cnke
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnkj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnkm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnkq
  · decide +kernel
  · decide +kernel

theorem part_cn : scan (.fork initial deck) 16 f_cn 2 132 33 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cna
  · apply takeCell
    · decide +kernel
    · exact part_cnb
  · apply takeCell
    · decide +kernel
    · exact part_cnc
  · apply takeCell
    · decide +kernel
    · exact part_cnd
  · apply takeCell
    · decide +kernel
    · exact part_cne
  · apply takeCell
    · decide +kernel
    · exact part_cnf
  · apply takeCell
    · decide +kernel
    · exact part_cng
  · apply takeCell
    · decide +kernel
    · exact part_cnh
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cnj
  · apply takeCell
    · decide +kernel
    · exact part_cnk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_coa : scan (.fork initial deck) 15 f_coa 3 142 340 = true := by decide +kernel
theorem part_coc : scan (.fork initial deck) 15 f_coc 3 342 342 = true := by decide +kernel
theorem part_cok : scan (.fork initial deck) 15 f_cok 3 1142 350 = true := by decide +kernel
theorem part_cola : scan (.fork initial deck) 14 f_cola 4 1242 3510 = true := by decide +kernel
theorem part_colc : scan (.fork initial deck) 14 f_colc 4 3242 3512 = true := by decide +kernel
theorem part_cole : scan (.fork initial deck) 14 f_cole 4 5242 3514 = true := by decide +kernel
theorem part_colf : scan (.fork initial deck) 14 f_colf 4 6242 3515 = true := by decide +kernel
theorem part_colg : scan (.fork initial deck) 14 f_colg 4 7242 3516 = true := by decide +kernel
theorem part_colj : scan (.fork initial deck) 14 f_colj 4 10242 3519 = true := by decide +kernel
theorem part_coln : scan (.fork initial deck) 14 f_coln 4 14242 3523 = true := by decide +kernel
theorem part_colr : scan (.fork initial deck) 14 f_colr 4 18242 3527 = true := by decide +kernel
theorem part_col : scan (.fork initial deck) 15 f_col 3 1242 351 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cola
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_colc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cole
  · apply takeCell
    · decide +kernel
    · exact part_colf
  · apply takeCell
    · decide +kernel
    · exact part_colg
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_colj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_coln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_colr
  · decide +kernel

theorem part_coma : scan (.fork initial deck) 14 f_coma 4 1342 3520 = true := by decide +kernel
theorem part_comc : scan (.fork initial deck) 14 f_comc 4 3342 3522 = true := by decide +kernel
theorem part_comee : scan (.fork initial deck) 13 f_comee 5 45342 35244 = true := by decide +kernel
theorem part_comei : scan (.fork initial deck) 13 f_comei 5 85342 35248 = true := by decide +kernel
theorem part_comek : scan (.fork initial deck) 13 f_comek 5 105342 35250 = true := by decide +kernel
theorem part_comem : scan (.fork initial deck) 13 f_comem 5 125342 35252 = true := by decide +kernel
theorem part_comep : scan (.fork initial deck) 13 f_comep 5 155342 35255 = true := by decide +kernel
theorem part_comer : scan (.fork initial deck) 13 f_comer 5 175342 35257 = true := by decide +kernel
theorem part_come : scan (.fork initial deck) 14 f_come 4 5342 3524 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comee
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comei
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comek
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comem
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comep
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comer
  · decide +kernel

theorem part_comf : scan (.fork initial deck) 14 f_comf 4 6342 3525 = true := by decide +kernel
theorem part_comg : scan (.fork initial deck) 14 f_comg 4 7342 3526 = true := by decide +kernel
theorem part_comi : scan (.fork initial deck) 14 f_comi 4 9342 3528 = true := by decide +kernel
theorem part_comj : scan (.fork initial deck) 14 f_comj 4 10342 3529 = true := by decide +kernel
theorem part_comk : scan (.fork initial deck) 14 f_comk 4 11342 3530 = true := by decide +kernel
theorem part_com : scan (.fork initial deck) 15 f_com 3 1342 352 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_coma
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_come
  · apply takeCell
    · decide +kernel
    · exact part_comf
  · apply takeCell
    · decide +kernel
    · exact part_comg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_comi
  · apply takeCell
    · decide +kernel
    · exact part_comj
  · apply takeCell
    · decide +kernel
    · exact part_comk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_con : scan (.fork initial deck) 15 f_con 3 1442 353 = true := by decide +kernel
theorem part_cooca : scan (.fork initial deck) 13 f_cooca 5 3542 35420 = true := by decide +kernel
theorem part_cooce : scan (.fork initial deck) 13 f_cooce 5 43542 35424 = true := by decide +kernel
theorem part_coocf : scan (.fork initial deck) 13 f_coocf 5 53542 35425 = true := by decide +kernel
theorem part_coocg : scan (.fork initial deck) 13 f_coocg 5 63542 35426 = true := by decide +kernel
theorem part_cooc : scan (.fork initial deck) 14 f_cooc 4 3542 3542 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cooca
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cooce
  · apply takeCell
    · decide +kernel
    · exact part_coocf
  · apply takeCell
    · decide +kernel
    · exact part_coocg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cooe : scan (.fork initial deck) 14 f_cooe 4 5542 3544 = true := by decide +kernel
theorem part_coog : scan (.fork initial deck) 14 f_coog 4 7542 3546 = true := by decide +kernel
theorem part_cooh : scan (.fork initial deck) 14 f_cooh 4 8542 3547 = true := by decide +kernel
theorem part_cooi : scan (.fork initial deck) 14 f_cooi 4 9542 3548 = true := by decide +kernel
theorem part_cooj : scan (.fork initial deck) 14 f_cooj 4 10542 3549 = true := by decide +kernel
theorem part_cook : scan (.fork initial deck) 14 f_cook 4 11542 3550 = true := by decide +kernel
theorem part_coom : scan (.fork initial deck) 14 f_coom 4 13542 3552 = true := by decide +kernel
theorem part_cooo : scan (.fork initial deck) 14 f_cooo 4 15542 3554 = true := by decide +kernel
theorem part_cooq : scan (.fork initial deck) 14 f_cooq 4 17542 3556 = true := by decide +kernel
theorem part_coor : scan (.fork initial deck) 14 f_coor 4 18542 3557 = true := by decide +kernel
theorem part_coos : scan (.fork initial deck) 14 f_coos 4 19542 3558 = true := by decide +kernel
theorem part_coo : scan (.fork initial deck) 15 f_coo 3 1542 354 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cooc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cooe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_coog
  · apply takeCell
    · decide +kernel
    · exact part_cooh
  · apply takeCell
    · decide +kernel
    · exact part_cooi
  · apply takeCell
    · decide +kernel
    · exact part_cooj
  · apply takeCell
    · decide +kernel
    · exact part_cook
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_coom
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cooo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cooq
  · apply takeCell
    · decide +kernel
    · exact part_coor
  · apply takeCell
    · decide +kernel
    · exact part_coos

theorem part_cop : scan (.fork initial deck) 15 f_cop 3 1642 355 = true := by decide +kernel
theorem part_coq : scan (.fork initial deck) 15 f_coq 3 1742 356 = true := by decide +kernel
theorem part_cor : scan (.fork initial deck) 15 f_cor 3 1842 357 = true := by decide +kernel
theorem part_cosg : scan (.fork initial deck) 14 f_cosg 4 7942 3586 = true := by decide +kernel
theorem part_cosi : scan (.fork initial deck) 14 f_cosi 4 9942 3588 = true := by decide +kernel
theorem part_coso : scan (.fork initial deck) 14 f_coso 4 15942 3594 = true := by decide +kernel
theorem part_cosp : scan (.fork initial deck) 14 f_cosp 4 16942 3595 = true := by decide +kernel
theorem part_cos : scan (.fork initial deck) 15 f_cos 3 1942 358 = true := by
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
    · exact part_cosg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cosi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_coso
  · apply takeCell
    · decide +kernel
    · exact part_cosp
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_co : scan (.fork initial deck) 16 f_co 2 142 34 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_coa
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_coc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cok
  · apply takeCell
    · decide +kernel
    · exact part_col
  · apply takeCell
    · decide +kernel
    · exact part_com
  · apply takeCell
    · decide +kernel
    · exact part_con
  · apply takeCell
    · decide +kernel
    · exact part_coo
  · apply takeCell
    · decide +kernel
    · exact part_cop
  · apply takeCell
    · decide +kernel
    · exact part_coq
  · apply takeCell
    · decide +kernel
    · exact part_cor
  · apply takeCell
    · decide +kernel
    · exact part_cos

theorem part_cpa : scan (.fork initial deck) 15 f_cpa 3 152 350 = true := by decide +kernel
theorem part_cpb : scan (.fork initial deck) 15 f_cpb 3 252 351 = true := by decide +kernel
theorem part_cpc : scan (.fork initial deck) 15 f_cpc 3 352 352 = true := by decide +kernel
theorem part_cpd : scan (.fork initial deck) 15 f_cpd 3 452 353 = true := by decide +kernel
theorem part_cpe : scan (.fork initial deck) 15 f_cpe 3 552 354 = true := by decide +kernel
theorem part_cpf : scan (.fork initial deck) 15 f_cpf 3 652 355 = true := by decide +kernel
theorem part_cph : scan (.fork initial deck) 15 f_cph 3 852 357 = true := by decide +kernel
theorem part_cpj : scan (.fork initial deck) 15 f_cpj 3 1052 359 = true := by decide +kernel
theorem part_cpl : scan (.fork initial deck) 15 f_cpl 3 1252 361 = true := by decide +kernel
theorem part_cp : scan (.fork initial deck) 16 f_cp 2 152 35 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cpa
  · apply takeCell
    · decide +kernel
    · exact part_cpb
  · apply takeCell
    · decide +kernel
    · exact part_cpc
  · apply takeCell
    · decide +kernel
    · exact part_cpd
  · apply takeCell
    · decide +kernel
    · exact part_cpe
  · apply takeCell
    · decide +kernel
    · exact part_cpf
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cph
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cpj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cpl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cqa : scan (.fork initial deck) 15 f_cqa 3 162 360 = true := by decide +kernel
theorem part_cqe : scan (.fork initial deck) 15 f_cqe 3 562 364 = true := by decide +kernel
theorem part_cqo : scan (.fork initial deck) 15 f_cqo 3 1562 374 = true := by decide +kernel
theorem part_cqqc : scan (.fork initial deck) 14 f_cqqc 4 3762 3762 = true := by decide +kernel
theorem part_cqqe : scan (.fork initial deck) 14 f_cqqe 4 5762 3764 = true := by decide +kernel
theorem part_cqqg : scan (.fork initial deck) 14 f_cqqg 4 7762 3766 = true := by decide +kernel
theorem part_cqqi : scan (.fork initial deck) 14 f_cqqi 4 9762 3768 = true := by decide +kernel
theorem part_cqqo : scan (.fork initial deck) 14 f_cqqo 4 15762 3774 = true := by decide +kernel
theorem part_cqqq : scan (.fork initial deck) 14 f_cqqq 4 17762 3776 = true := by decide +kernel
theorem part_cqqr : scan (.fork initial deck) 14 f_cqqr 4 18762 3777 = true := by decide +kernel
theorem part_cqq : scan (.fork initial deck) 15 f_cqq 3 1762 376 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqqc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqqe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqqg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqqi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqqq
  · apply takeCell
    · decide +kernel
    · exact part_cqqr
  · decide +kernel

theorem part_cqr : scan (.fork initial deck) 15 f_cqr 3 1862 377 = true := by decide +kernel
theorem part_cqse : scan (.fork initial deck) 14 f_cqse 4 5962 3784 = true := by decide +kernel
theorem part_cqsg : scan (.fork initial deck) 14 f_cqsg 4 7962 3786 = true := by decide +kernel
theorem part_cqsi : scan (.fork initial deck) 14 f_cqsi 4 9962 3788 = true := by decide +kernel
theorem part_cqsk : scan (.fork initial deck) 14 f_cqsk 4 11962 3790 = true := by decide +kernel
theorem part_cqsm : scan (.fork initial deck) 14 f_cqsm 4 13962 3792 = true := by decide +kernel
theorem part_cqs : scan (.fork initial deck) 15 f_cqs 3 1962 378 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqse
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqsg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqsi
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqsk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqsm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cq : scan (.fork initial deck) 16 f_cq 2 162 36 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cqa
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqe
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
    · exact part_cqo
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cqq
  · apply takeCell
    · decide +kernel
    · exact part_cqr
  · apply takeCell
    · decide +kernel
    · exact part_cqs

theorem part_crag : scan (.fork initial deck) 14 f_crag 4 6172 3706 = true := by decide +kernel
theorem part_crah : scan (.fork initial deck) 14 f_crah 4 7172 3707 = true := by decide +kernel
theorem part_cral : scan (.fork initial deck) 14 f_cral 4 11172 3711 = true := by decide +kernel
theorem part_cram : scan (.fork initial deck) 14 f_cram 4 12172 3712 = true := by decide +kernel
theorem part_cran : scan (.fork initial deck) 14 f_cran 4 13172 3713 = true := by decide +kernel
theorem part_crao : scan (.fork initial deck) 14 f_crao 4 14172 3714 = true := by decide +kernel
theorem part_cras : scan (.fork initial deck) 14 f_cras 4 18172 3718 = true := by decide +kernel
theorem part_cra : scan (.fork initial deck) 15 f_cra 3 172 370 = true := by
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
    · exact part_crag
  · apply takeCell
    · decide +kernel
    · exact part_crah
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cral
  · apply takeCell
    · decide +kernel
    · exact part_cram
  · apply takeCell
    · decide +kernel
    · exact part_cran
  · apply takeCell
    · decide +kernel
    · exact part_crao
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cras

theorem part_crb : scan (.fork initial deck) 15 f_crb 3 272 371 = true := by decide +kernel
theorem part_crci : scan (.fork initial deck) 14 f_crci 4 8372 3728 = true := by decide +kernel
theorem part_crcj : scan (.fork initial deck) 14 f_crcj 4 9372 3729 = true := by decide +kernel
theorem part_crclb : scan (.fork initial deck) 13 f_crclb 5 21372 37311 = true := by decide +kernel
theorem part_crcle : scan (.fork initial deck) 13 f_crcle 5 51372 37314 = true := by decide +kernel
theorem part_crclg : scan (.fork initial deck) 13 f_crclg 5 71372 37316 = true := by decide +kernel
theorem part_crcli : scan (.fork initial deck) 13 f_crcli 5 91372 37318 = true := by decide +kernel
theorem part_crcln : scan (.fork initial deck) 13 f_crcln 5 141372 37323 = true := by decide +kernel
theorem part_crcl : scan (.fork initial deck) 14 f_crcl 4 11372 3731 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crclb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crcle
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crclg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crcli
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crcln
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_crcm : scan (.fork initial deck) 14 f_crcm 4 12372 3732 = true := by decide +kernel
theorem part_crcn : scan (.fork initial deck) 14 f_crcn 4 13372 3733 = true := by decide +kernel
theorem part_crco : scan (.fork initial deck) 14 f_crco 4 14372 3734 = true := by decide +kernel
theorem part_crcp : scan (.fork initial deck) 14 f_crcp 4 15372 3735 = true := by decide +kernel
theorem part_crcq : scan (.fork initial deck) 14 f_crcq 4 16372 3736 = true := by decide +kernel
theorem part_crcr : scan (.fork initial deck) 14 f_crcr 4 17372 3737 = true := by decide +kernel
theorem part_crc : scan (.fork initial deck) 15 f_crc 3 372 372 = true := by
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
    · exact part_crci
  · apply takeCell
    · decide +kernel
    · exact part_crcj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crcl
  · apply takeCell
    · decide +kernel
    · exact part_crcm
  · apply takeCell
    · decide +kernel
    · exact part_crcn
  · apply takeCell
    · decide +kernel
    · exact part_crco
  · apply takeCell
    · decide +kernel
    · exact part_crcp
  · apply takeCell
    · decide +kernel
    · exact part_crcq
  · apply takeCell
    · decide +kernel
    · exact part_crcr
  · decide +kernel

theorem part_crd : scan (.fork initial deck) 15 f_crd 3 472 373 = true := by decide +kernel
theorem part_cre : scan (.fork initial deck) 15 f_cre 3 572 374 = true := by decide +kernel
theorem part_crfb : scan (.fork initial deck) 14 f_crfb 4 1672 3751 = true := by decide +kernel
theorem part_crfc : scan (.fork initial deck) 14 f_crfc 4 2672 3752 = true := by decide +kernel
theorem part_crfg : scan (.fork initial deck) 14 f_crfg 4 6672 3756 = true := by decide +kernel
theorem part_crfi : scan (.fork initial deck) 14 f_crfi 4 8672 3758 = true := by decide +kernel
theorem part_crf : scan (.fork initial deck) 15 f_crf 3 672 375 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crfb
  · apply takeCell
    · decide +kernel
    · exact part_crfc
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crfg
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crfi
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_crgj : scan (.fork initial deck) 14 f_crgj 4 9772 3769 = true := by decide +kernel
theorem part_crgm : scan (.fork initial deck) 14 f_crgm 4 12772 3772 = true := by decide +kernel
theorem part_crgp : scan (.fork initial deck) 14 f_crgp 4 15772 3775 = true := by decide +kernel
theorem part_crgq : scan (.fork initial deck) 14 f_crgq 4 16772 3776 = true := by decide +kernel
theorem part_crgr : scan (.fork initial deck) 14 f_crgr 4 17772 3777 = true := by decide +kernel
theorem part_crgs : scan (.fork initial deck) 14 f_crgs 4 18772 3778 = true := by decide +kernel
theorem part_crg : scan (.fork initial deck) 15 f_crg 3 772 376 = true := by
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
    · exact part_crgj
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crgm
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crgp
  · apply takeCell
    · decide +kernel
    · exact part_crgq
  · apply takeCell
    · decide +kernel
    · exact part_crgr
  · apply takeCell
    · decide +kernel
    · exact part_crgs

theorem part_crhb : scan (.fork initial deck) 14 f_crhb 4 1872 3771 = true := by decide +kernel
theorem part_crhe : scan (.fork initial deck) 14 f_crhe 4 4872 3774 = true := by decide +kernel
theorem part_crhg : scan (.fork initial deck) 14 f_crhg 4 6872 3776 = true := by decide +kernel
theorem part_crhk : scan (.fork initial deck) 14 f_crhk 4 10872 3780 = true := by decide +kernel
theorem part_crhm : scan (.fork initial deck) 14 f_crhm 4 12872 3782 = true := by decide +kernel
theorem part_crh : scan (.fork initial deck) 15 f_crh 3 872 377 = true := by
  apply attach
  apply all19
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crhb
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crhe
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crhg
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crhk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crhm
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_cri : scan (.fork initial deck) 15 f_cri 3 972 378 = true := by decide +kernel
theorem part_crj : scan (.fork initial deck) 15 f_crj 3 1072 379 = true := by decide +kernel
theorem part_crl : scan (.fork initial deck) 15 f_crl 3 1272 381 = true := by decide +kernel
theorem part_crn : scan (.fork initial deck) 15 f_crn 3 1472 383 = true := by decide +kernel
theorem part_cro : scan (.fork initial deck) 15 f_cro 3 1572 384 = true := by decide +kernel
theorem part_cr : scan (.fork initial deck) 16 f_cr 2 172 37 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_cra
  · apply takeCell
    · decide +kernel
    · exact part_crb
  · apply takeCell
    · decide +kernel
    · exact part_crc
  · apply takeCell
    · decide +kernel
    · exact part_crd
  · apply takeCell
    · decide +kernel
    · exact part_cre
  · apply takeCell
    · decide +kernel
    · exact part_crf
  · apply takeCell
    · decide +kernel
    · exact part_crg
  · apply takeCell
    · decide +kernel
    · exact part_crh
  · apply takeCell
    · decide +kernel
    · exact part_cri
  · apply takeCell
    · decide +kernel
    · exact part_crj
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crl
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_crn
  · apply takeCell
    · decide +kernel
    · exact part_cro
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem part_csg : scan (.fork initial deck) 15 f_csg 3 782 386 = true := by decide +kernel
theorem part_csq : scan (.fork initial deck) 15 f_csq 3 1782 396 = true := by decide +kernel
theorem part_cssc : scan (.fork initial deck) 14 f_cssc 4 3982 3982 = true := by decide +kernel
theorem part_csse : scan (.fork initial deck) 14 f_csse 4 5982 3984 = true := by decide +kernel
theorem part_cssf : scan (.fork initial deck) 14 f_cssf 4 6982 3985 = true := by decide +kernel
theorem part_cssg : scan (.fork initial deck) 14 f_cssg 4 7982 3986 = true := by decide +kernel
theorem part_cssh : scan (.fork initial deck) 14 f_cssh 4 8982 3987 = true := by decide +kernel
theorem part_cssi : scan (.fork initial deck) 14 f_cssi 4 9982 3988 = true := by decide +kernel
theorem part_cssj : scan (.fork initial deck) 14 f_cssj 4 10982 3989 = true := by decide +kernel
theorem part_cssk : scan (.fork initial deck) 14 f_cssk 4 11982 3990 = true := by decide +kernel
theorem part_cssm : scan (.fork initial deck) 14 f_cssm 4 13982 3992 = true := by decide +kernel
theorem part_cssn : scan (.fork initial deck) 14 f_cssn 4 14982 3993 = true := by decide +kernel
theorem part_csso : scan (.fork initial deck) 14 f_csso 4 15982 3994 = true := by decide +kernel
theorem part_cssp : scan (.fork initial deck) 14 f_cssp 4 16982 3995 = true := by decide +kernel
theorem part_cssq : scan (.fork initial deck) 14 f_cssq 4 17982 3996 = true := by decide +kernel
theorem part_cssr : scan (.fork initial deck) 14 f_cssr 4 18982 3997 = true := by decide +kernel
theorem part_css : scan (.fork initial deck) 15 f_css 3 1982 398 = true := by
  apply attach
  apply all19
  · decide +kernel
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cssc
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_csse
  · apply takeCell
    · decide +kernel
    · exact part_cssf
  · apply takeCell
    · decide +kernel
    · exact part_cssg
  · apply takeCell
    · decide +kernel
    · exact part_cssh
  · apply takeCell
    · decide +kernel
    · exact part_cssi
  · apply takeCell
    · decide +kernel
    · exact part_cssj
  · apply takeCell
    · decide +kernel
    · exact part_cssk
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_cssm
  · apply takeCell
    · decide +kernel
    · exact part_cssn
  · apply takeCell
    · decide +kernel
    · exact part_csso
  · apply takeCell
    · decide +kernel
    · exact part_cssp
  · apply takeCell
    · decide +kernel
    · exact part_cssq
  · apply takeCell
    · decide +kernel
    · exact part_cssr
  · decide +kernel

theorem part_cs : scan (.fork initial deck) 16 f_cs 2 182 38 = true := by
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
    · exact part_csg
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
    · exact part_csq
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part_css

theorem part_c : scan (.fork initial deck) 17 f_c 1 2 2 = true := by
  apply attach
  apply all19
  · apply takeCell
    · decide +kernel
    · exact part_ca
  · apply takeCell
    · decide +kernel
    · exact part_cb
  · apply takeCell
    · decide +kernel
    · exact part_cc
  · apply takeCell
    · decide +kernel
    · exact part_cd
  · apply takeCell
    · decide +kernel
    · exact part_ce
  · apply takeCell
    · decide +kernel
    · exact part_cf
  · apply takeCell
    · decide +kernel
    · exact part_cg
  · apply takeCell
    · decide +kernel
    · exact part_ch
  · apply takeCell
    · decide +kernel
    · exact part_ci
  · apply takeCell
    · decide +kernel
    · exact part_cj
  · apply takeCell
    · decide +kernel
    · exact part_ck
  · apply takeCell
    · decide +kernel
    · exact part_cl
  · apply takeCell
    · decide +kernel
    · exact part_cm
  · apply takeCell
    · decide +kernel
    · exact part_cn
  · apply takeCell
    · decide +kernel
    · exact part_co
  · apply takeCell
    · decide +kernel
    · exact part_cp
  · apply takeCell
    · decide +kernel
    · exact part_cq
  · apply takeCell
    · decide +kernel
    · exact part_cr
  · apply takeCell
    · decide +kernel
    · exact part_cs

end FourPhase.Prefix.Peaks
