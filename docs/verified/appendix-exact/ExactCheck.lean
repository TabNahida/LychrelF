import ExactCheck01
import ExactCheck02
import ExactCheck03
import ExactCheck04
import ExactCheck05
import ExactCheck06
import ExactCheck07
import ExactCheck08
import ExactCheck09
import ExactCheck10
import ExactCheck11
import ExactCheck12
import ExactCheck13
import ExactCheck14
import ExactCheck15
import ExactCheck16
import ExactCheck17
import ExactCheck18

namespace FourPhase.Prefix.Exacts
theorem checked : Valid 17 deck := by
  apply allLead
  · apply takeCell
    · decide +kernel
    · exact part_b
  · apply takeCell
    · decide +kernel
    · exact part_c
  · apply takeCell
    · decide +kernel
    · exact part_d
  · apply takeCell
    · decide +kernel
    · exact part_e
  · apply takeCell
    · decide +kernel
    · exact part_f
  · apply takeCell
    · decide +kernel
    · exact part_g
  · apply takeCell
    · decide +kernel
    · exact part_h
  · apply takeCell
    · decide +kernel
    · exact part_i
  · apply takeCell
    · decide +kernel
    · exact part_j
  · apply takeCell
    · decide +kernel
    · exact part_k
  · apply takeCell
    · decide +kernel
    · exact part_l
  · apply takeCell
    · decide +kernel
    · exact part_m
  · apply takeCell
    · decide +kernel
    · exact part_n
  · apply takeCell
    · decide +kernel
    · exact part_o
  · apply takeCell
    · decide +kernel
    · exact part_p
  · apply takeCell
    · decide +kernel
    · exact part_q
  · apply takeCell
    · decide +kernel
    · exact part_r
  · apply takeCell
    · decide +kernel
    · exact part_s

#print axioms FourPhase.Prefix.Exacts.checked
end FourPhase.Prefix.Exacts
