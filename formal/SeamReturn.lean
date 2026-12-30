import SeamSamples

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

theorem period (e : t%53=u%53) : code t=code u := by rw [code,code,e]

theorem sample_start : copies source 112 0 53 := by
  intro t h
  have b := (reference t (by omega)).1
  simpa only [sample,code,Nat.zero_add,Nat.mod_eq_of_lt h] using b

theorem seen : copies witness 110 48 135 := by
  intro t h
  have b := (attained t (by omega)).1
  simpa only [aim,h,ite_true] using b

theorem misread : ¬copies witness 110 48 136 := by
  intro h
  have c : cut (O witness 135) 110=gate 1 := (attained 135 (by decide)).1.2
  have b : gate 1=gate (code (48+135)) := c.symm.trans (h 135 (by decide)).2
  exact (by decide : gate 1≠gate (code (48+135))) b

theorem shift {x j p n m k u : Nat} (s : copies x j p n)
    (e : (p+k)%53=u%53) (l : k+m≤n) :
    copies (O x k) j u m := by
  intro t h
  rw [←Read.shift,←period (t:=p+(k+t)) (u:=u+t) (by omega)]
  exact s _ (by omega)

def round (p : Nat) := (47+53-p%53)%53
def bound (p : Nat) := 83+round p
def start (p : Nat) := (p%53+5)%53

theorem length (p : Nat) : start p+bound p=135 := by
  unfold start bound round
  omega

theorem reach (p : Nat) :
    0<O witness (start p) ∧ copies (O witness (start p)) 110 p (bound p) ∧
    ∀ t, t<bound p → DecimalExtension.avoids (O witness (start p)) t := by
  have w : 0<witness := by decide
  have q := length p
  refine ⟨DecimalStrip.pos w _,shift seen (by unfold start;omega) (by omega),?_⟩
  intro t h
  have e := marked attained w (i:=start p+t) (by omega) rfl
  unfold DecimalExtension.avoids at *
  rw [←Read.shift,←Nat.add_assoc]
  exact e

end DecimalSeam
