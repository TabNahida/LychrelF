import StripPadded

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

abbrev Word10 := Word 10

def wrap (x y : Fin 10) (w : Word10) : Word10 := x :: (w ++ [y])

theorem size (x y : Fin 10) (w : Word10) :
    (wrap x y w).length = w.length+2 := by simp [wrap,Nat.add_assoc]

theorem reverse_wrap (x y : Fin 10) (w : Word10) :
    (wrap x y w).reverse = wrap y x w.reverse := by simp [wrap]

theorem pal_wrap (x y : Fin 10) (w : Word10) :
    wrap x y w = (wrap x y w).reverse ↔ x=y ∧ w=w.reverse := by
  rw [reverse_wrap]
  constructor
  · intro p
    obtain ⟨e,f⟩ := List.cons.inj p
    subst y
    exact ⟨rfl,List.append_cancel_right f⟩
  rintro ⟨rfl,h⟩
  exact congrArg (wrap x x) h

theorem wrap_lead (x y : Fin 10) (w : Word10) :
    lead (wrap x y w).reverse = y.val := by rw [reverse_wrap];rfl

theorem number (x y : Fin 10) (w : Word10) :
    fromLow (wrap x y w) = x.val + 10*(fromLow w + 10^w.length*y.val) := by
  simp [wrap,fromLow,fromLow_append]

/-- Gate.a stores the offset plus one. Width is part of the relation,
    so leading zeros of an inner word survive the reversal. -/
def MiddleStep (d : Nat) (s : Gate) (u v : Word10) : Prop :=
  10^v.length = d * 10^u.length ∧
  fromLow u + fromLow u.reverse + s.c + s.a*10^u.length =
     fromLow v + 10^u.length

theorem peel (u v : Word10) (x y l h : Fin 10)
    (law : Cell d s t (x.val+y.val) h.val l.val) :
    MiddleStep d s (wrap x y u) (wrap l h v) ↔ MiddleStep d t u v := by
  obtain ⟨_,_,_,a,b⟩ := law
  unfold MiddleStep
  rw [size,size,reverse_wrap,number,number,number]
  simp only [List.length_reverse,Nat.pow_succ]
  have eq : 10^v.length*10*10 = d*(10^u.length*10*10) ↔
        10^v.length=d*10^u.length := by rw [← Nat.mul_assoc d,← Nat.mul_assoc d];omega
  rw [eq]
  apply and_congr_right
  intro len
  rw [len]
  have z := congrArg (fun q => q*10^u.length) a
  simp only [Nat.add_mul,Nat.mul_assoc] at z
  rw [show d*10^u.length*h.val=d*(h.val*10^u.length) by
        rw [Nat.mul_assoc,Nat.mul_comm (10^u.length)]]
  rw [Nat.mul_comm (10^u.length) y.val,Nat.mul_comm (10^u.length) x.val]
  rw [←Nat.mul_assoc s.a,←Nat.mul_assoc s.a]
  omega

def core (w : Word10) (j : Nat) := (w.drop j).take (w.length-2*j)

theorem core_len (w : Word10) (j : Nat) : (core w j).length=w.length-2*j := by
  simp only [core,List.length_take,List.length_drop]
  omega

theorem outer (w : Word10) : core w 0=w := by simp [core]

def atD (w : Word10) (j : Nat) : Fin 10 :=
  ⟨Middle.atPos w j,Middle.small ten _ _⟩

theorem at_eq (w : Word10) (h : j<w.length) : atD w j=w[j] := by
  apply Fin.ext
  simp [atD,Middle.atPos,h]

theorem unfold_core (w : Word10) (h : 2*j+2≤w.length) :
    core w j=wrap (atD w j) (atD w.reverse j) (core w (j+1)) := by
  have hj : j<w.length := by omega
  have k : w.length-2*(j+1)<(w.drop (j+1)).length := by rw [List.length_drop];omega
  have z : atD w.reverse j=(w.drop (j+1))[w.length-2*(j+1)] := by
    apply Fin.ext
    rw [List.getElem_drop]
    change Middle.atPos w.reverse j=_
    rw [Middle.reflected w hj]
    simp only [Middle.atPos,List.getElem?_eq_getElem (show w.length-1-j<w.length by omega),
      Option.map_some,Option.getD_some]
    have a : w.length-1-j = j+1+(w.length-2*(j+1)) := by omega
    grind
  unfold core wrap
  rw [List.drop_eq_getElem_cons hj,at_eq w hj,z,←List.take_succ_eq_append_getElem k]
  rw [show w.length-2*j=w.length-2*(j+1)+1+1 by omega,List.take_succ_cons]

end DecimalLanguage
