import SeamInput
import SeamMirror

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Middle (low high pair atPos)
open Coded (digits lead)

def number (w a : Nat) := Coded.value (word w a)
def sums (w a : Nat) := a%P w+mirror w a%P w

def validWord (w a : Nat) :=
  decide (0<w ∧ w≤capacity ∧ 0<lane a 0) && limited w 9 a

variable {a w : Nat}

theorem sides (h : validWord w a=true) :
    0<number w a ∧ W (number w a)=w ∧
    ∀ j, j<w → high ten (number w a) j=lane a j ∧ low ten (number w a) j=lane (mirror w a) j := by
  simp only [validWord,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨s,k,l⟩,z⟩ := h
  have v (i : Nat) (e : i<w) : atPos (word w a) i=lane a i := by
    simpa using letter z e []
  have m : 0<lead (word w a) := by
    rw [lead,List.head?_eq_getElem?]
    change 0<atPos (word w a) 0
    rwa [v 0 s]
  obtain ⟨p,r⟩ := Coded.correct ten (word w a) m
  rw [len] at p
  change digits ten (number w a)=(word w a).reverse at r
  refine ⟨Nat.lt_of_lt_of_le s p,?_,?_⟩
  · rw [W,Middle.width,r,List.length_reverse,len]
  intro i e
  rw [high,low,r,List.reverse_reverse,v i e,Middle.reflected _ (by rw [len];exact e),len,
    v _ (by omega),reversal a e k]
  exact ⟨rfl,rfl⟩

theorem start_sums (h : validWord w a=true) (j : Nat) :
    lane (sums w a) j=pair ten (number w a) j := by
  have v := sides h
  simp only [validWord,Bool.and_eq_true,decide_eq_true_eq] at h
  have l (i : Nat) (_ : i≤j) :
      lane (a%P w) i+1*lane (mirror w a%P w) i<256 := by
    by_cases e : i<w
    · have u := bound h.2 e
      have y := bound h.2 (by omega : w-1-i<w)
      rw [drop _ e,drop _ e,reversal a e h.1.2.1]
      omega
    rw [beyond _ (by omega : w≤i),beyond _ (by omega : w≤i)]
    decide
  have q := weighted l
  rw [Nat.one_mul,Nat.one_mul] at q
  rw [sums,q]
  by_cases e : j<w
  · obtain ⟨u,y⟩ := v.2.2 j e
    rw [pair,u,y,drop _ e,drop _ e,Nat.add_comm]
  rw [beyond _ (by omega : w≤j),beyond _ (by omega : w≤j),
    Middle.pair_past ten (by change W _≤j; rw [v.2.1]; omega)]

end DecimalSeam.Bytes
