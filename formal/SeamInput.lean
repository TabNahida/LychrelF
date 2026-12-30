import SeamFrame

namespace DecimalSeam.Bytes
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Coded
open Middle (atPos high low pair)

/-- Turn two arrays of bytes into an ordinary integer with the given
first and last digits. The second array starts at the units digit. -/
def word (n a : Nat) : Word 10 :=
  (List.range n).map fun j => ⟨lane a j%10,Nat.mod_lt _ (by decide)⟩

def valueOf (n a b : Nat) := value (word n a ++ (word n b).reverse)

theorem len (n a : Nat) : (word n a).length=n := by simp [word]

variable {a b : Nat}

theorem letter (h : limited n 9 a=true) (k : j<n) (v : Word 10) :
    atPos (word n a ++ v) j=lane a j := by
  have e : j<(word n a).length := by rw [len]; exact k
  have d := bound h k
  rw [atPos,List.getElem?_append_left e]
  simp [word,k,Nat.mod_eq_of_lt (show lane a j<10 by omega)]

theorem representation (h : limited n 9 a=true) (k : 0<n) (s : 0<lane a 0)
    (b : Nat) : (digits ten (valueOf n a b)).reverse=word n a ++ (word n b).reverse := by
  let w := word n a ++ (word n b).reverse
  have u : 0<atPos w 0 := by unfold w;rw [letter h k];exact s
  have m : 0<lead w := by
    rw [lead,List.head?_eq_getElem?]
    exact u
  exact (congrArg List.reverse (correct ten w m).2).trans (List.reverse_reverse w)

theorem input (h : limited n 9 a=true) (f : limited n 9 b=true) (k : 0<n) (s : 0<lane a 0) :
    let x := valueOf n a b
    0<x ∧ W x=2*n ∧ ∀ j, j<n → high ten x j=lane a j ∧ low ten x j=lane b j := by
  have e := representation h k s b
  have m : W (valueOf n a b)=2*n := by
    unfold W Middle.width
    rw [←List.length_reverse,e,List.length_append,List.length_reverse,len,len]
    omega
  refine ⟨Middle.positive ten (show 0<W (valueOf n a b) by omega),m,?_⟩
  intro j v
  dsimp only [high,low]
  constructor
  · rw [e,letter h v]
  rw [←List.reverse_reverse (digits ten (valueOf n a b)),e,List.reverse_append,
    List.reverse_reverse,letter f v]

end DecimalSeam.Bytes
