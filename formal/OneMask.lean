import CarryMirror

/-! Symmetric binary masks for the one-step shift. The mask occupies
indices 3 through d, with three padding zeros at either end. -/
namespace OneShift
open ColumnTape
set_option maxHeartbeats 2300000
variable {d b i : Nat} {c : Nat → Nat}

def smooth (a b c : Nat) := b≤a+c ∧ a+c≤b+1

structure Mask (d : Nat) (c : Nat → Nat) : Prop where
  size : 4≤d
  bit : ∀ i, c i≤1
  zero : c 0=0
  one : c 1=0
  two : c 2=0
  first : c 3=1
  sym : ∀ i, i≤d+3 → c i=c (d+3-i)
  runs : ∀ i, i≤d+1 → smooth (c i) (c (i+1)) (c (i+2))

def flag (c : Nat → Nat) (i : Nat) := c i+c (i+2)-c (i+1)
def row (b : Nat) (c : Nat → Nat) (i : Nat) := (b-2)*c (i+2)+flag c i
def input (b : Nat) (c : Nat → Nat) (i : Nat) := row b c (i+1)
def seed (b d : Nat) (c : Nat → Nat) := num b d (input b c)

namespace Mask
variable (h : Mask d c)
include h

theorem last : c d=1 ∧ c (d+1)=0 ∧ c (d+2)=0 ∧ c (d+3)=0 := by
  have i := h.sym 3 (by omega)
  have j := h.sym 2 (by omega)
  have k := h.sym 1 (by omega)
  have l := h.sym 0 (by omega)
  exact ⟨i.symm.trans h.first,j.symm.trans h.two,k.symm.trans h.one,l.symm.trans h.zero⟩

theorem flags (hi : i≤d+1) :
    flag c i≤1 ∧ c i+c (i+2)=c (i+1)+flag c i := by
  have p := h.runs i hi
  unfold flag smooth at *
  omega

theorem reflected (hi : i<d) :
    c (d-1-i+1)=c (i+3) ∧ c (d-1-i+2)=c (i+2) ∧ c (d-1-i+3)=c (i+1) := by
  rw [h.sym (i+3) (by omega),h.sym (i+2) (by omega),h.sym (i+1) (by omega)]
  rw [show d+3-(i+3)=d-1-i+1 by omega,show d+3-(i+2)=d-1-i+2 by omega,
    show d+3-(i+1)=d-1-i+3 by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem legal (hb : 2<b) : Legal b d (input b c) := by
  intro i hi
  have a := (h.flags (i:=i+1) (by omega)).1
  have e := Nat.mul_le_mul_left (b-2) (h.bit (i+3))
  rw [Nat.mul_one] at e
  change (b-2)*c (i+3)+flag c (i+1)<b
  omega

theorem top (b : Nat) : input b c (d-1)=1 := by
  have := h.size
  obtain ⟨p,q,r,_⟩ := h.last
  simp [input,row,flag,show d-1+1=d by omega,p,q,r]

theorem data (hb : 2<b) : 0<seed b d c ∧ Ordinary.width b (seed b d c)=d ∧
    Ordinary.rev b (seed b d c) = num b d (mirror d (input b c)) := by
  have hb' : 1<b := by omega
  have size := h.size
  have len := (exactDigits hb' (h.legal hb) (by rw [h.top]; decide) (by omega)).1
  refine ⟨Middle.positive hb' (by unfold seed; omega),?_,?_⟩
  · rw [Ordinary.width_eq hb']
    exact len
  · exact reverseNum hb' (h.legal hb) (by rw [h.top]; decide) (by omega)

theorem leading (b : Nat) :
    row b c 0=0 ∧ row b c d=1 ∧ flag c 0=0 ∧ flag c d=1 := by
  obtain ⟨p,q,r,_⟩ := h.last
  simp [row,flag,p,q,r,h.zero,h.one,h.two]

theorem value (b : Nat) : num b (d+1) (row b c) = b*seed b d c := by
  rw [num,(h.leading b).1,Nat.zero_add]
  rfl

theorem shiftColumn (hb : 2<b) (hi : i<d) :
    input b c i + mirror d (input b c) i + flag c i = row b c i + b*flag c (i+1) := by
  obtain ⟨p,q,r⟩ := h.reflected hi
  have e : mirror d (input b c) i = (b-2)*c (i+1)+flag c (i+1) := by
    change (b-2)*c (d-1-i+3)+(c (d-1-i+1)+c (d-1-i+3)-c (d-1-i+2)) =
      (b-2)*c (i+1)+(c (i+1)+c (i+3)-c (i+2))
    rw [p,q,r,Nat.add_comm (c (i+3))]
  rw [e]
  have g := congrArg ((b-2)*·) (h.flags (i:=i+1) (by omega)).2
  simp only [Nat.mul_add] at g
  have b' : b*flag c (i+1)=(b-2)*flag c (i+1)+2*flag c (i+1) := by
    rw [←Nat.add_mul,show b-2+2=b by omega]
  unfold input row
  rw [b']
  simp only [Nat.add_assoc,Nat.reduceAdd] at g ⊢
  omega

theorem realize (hb : 2<b) :
    Ordinary.orbit b (seed b d c) 1=b*seed b d c := by
  have a := transfer (b:=b) (d:=d) (u:=fun i => input b c i+mirror d (input b c) i)
    (v:=row b c) (c:=flag c) (fun _ hi => h.shiftColumn hb hi)
  obtain ⟨_,r,f,g⟩ := h.leading b
  rw [plus,f,Nat.add_zero,g] at a
  rw [Ordinary.orbit,Ordinary.orbit,(h.data hb).2.2,←h.value b,shift,r]
  exact a

end Mask
end OneShift
