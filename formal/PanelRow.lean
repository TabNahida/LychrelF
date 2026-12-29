import PanelSharp

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

open Middle (pair high low next upper lower)
variable {d : Nat} {G : Nat → Gate} {p : Nat → Nat}

def first : Gate := ⟨1,0⟩
def gain (d : Nat) := if d=10 then 1 else 0
def last (d q : Nat) : Gate := ⟨1+gain d*(q%10),gain d⟩

theorem left_edge (p : 0<x) : cut x 0=first := by
  have e := (Middle.grows ten x p).2
  unfold cut first
  rcases Middle.bit ten (n:=x) (j:=0) with h|h
  · simp [h,lower,Middle.carry]
  simp [h,e h,lower,Middle.carry]

theorem gain_value (x : Nat) : gain (factor x)=upper ten x 0 := by
  rcases Middle.bit ten (n:=x) (j:=0) with h|h <;> simp [gain,factor,h]

theorem right_edge (p : 0<x) :
    cut x (W x)=last (factor x) (pair ten x 0) := by
  have g : upper ten x (W x)=0 := by
    simp [upper,W,Middle.carry]
  have z : lower ten x (W x)=upper ten x 0 := by
    simp [lower,upper,W]
  unfold last cut
  rw [gain_value,g,z]
  rcases Middle.bit ten (n:=x) (j:=0) with u|u
  · simp [u]
  have r : W (next 10 x)=W x+1 := (Middle.grows ten x p).1.trans (by rw [u])
  have m : high ten (next 10 x) (W x)=low ten (next 10 x) (W (next 10 x)-1-W x) :=
    Middle.reflected _ (show W x<W (next 10 x) by omega)
  rw [r,show W x+1-1-W x=0 by omega] at m
  have c := Middle.low_column ten x 0
  have b : low ten (next 10 x) 0 < 10 := Middle.small ten _ _
  rw [show lower ten x 0=0 by rfl] at c
  have y : low ten (next 10 x) 0=pair ten x 0%10 := by omega
  simp [u,m,y,Nat.add_comm]

structure GoodRow (x d : Nat) (G : Nat → Gate) (p : Nat → Nat) : Prop where
  start : G 0=first
  finish : G (W x)=last d (pair ten x 0)
  fit : ∀ j, j<W x → Fits ⟨d,G j,G (j+1)⟩ (pair ten x j) (p j)

theorem GoodRow.low_eq (e : GoodRow x d G p) (h : j≤W x) : (G j).c=(cut x j).c := by
  induction j with
  | zero => rw [e.start];rfl
  | succ j ih =>
    have t := ih (by omega)
    obtain ⟨_,_,_,u,v,r,_⟩ := e.fit j (by omega)
    have a : Cell d (G j) (G (j+1)) (pair ten x j) u v := r
    have b := DecimalStrip.at_cell (x:=x) (j:=j) (by omega)
    exact (DecimalStrip.unique_low a.2.2.2.2
      (by rw [t]; exact b.2.2.2.2) a.2.2.1 b.2.2.1).1

theorem GoodRow.mode (r : 0<x) (e : GoodRow x d G p) : d=factor x := by
  have h := e.low_eq (Nat.le_refl _)
  rw [e.finish,right_edge r] at h
  have b := (e.fit 0 (Middle.width_pos ten r)).1
  change d=1 ∨ d=10 at b
  change gain d=gain (factor x) at h
  rcases b with g|g <;> rcases DecimalStrip.factor_cases x with k|k <;>
    simp [gain,g,k] at h ⊢

end DecimalPanel
