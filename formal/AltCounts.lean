import AltHeads

/-! Counts with fixed low letters. Each ordered triple consists of
the two low letters and one complete period of high letters. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 6500000
variable {b x z n y p q r f t : Nat} {w : List Nat}
abbrev Record := Nat × Nat × List Nat

def Listed (b t x z : Nat) (a : Record) :=
    a.1=x ∧ a.2.1=z ∧ Hit b x z (2*t+1) a.2.2

theorem listed (h : Card (Hit b x z (2*t+1)) n) : Card (Listed b t x z) n := by
  apply (h.image (fun w => (x,z,w)) (by intro i j h;simpa using h)).change
  rintro ⟨a,c,h⟩
  simp [Listed,eq_comm];grind

theorem atZero (hb : 4≤b) (t : Nat) : Card (Listed b t 0 1) (bottom t) := by
  have c := countFree (b:=b) (x:=0) (z:=1) (p:=2) (by omega) (by omega)
    (by omega) (by decide) 2 (2*t+1)
  rw [show kind b 0=.low by simp [kind],show kind b 1=.mid by
    simp [kind,show (2:Nat)≠b by omega],(values t).1] at c
  apply listed
  apply (countHead c 0 0 1 1).change
  intro w
  rw [ordinaryHead hb (by omega) rfl];simp [show (2:Nat)<b by omega]

theorem atTop (hb : 4≤b) (t : Nat) : Card (Listed b t (b-2) (b-1)) (upper t) := by
  have c := countFree (b:=b) (x:=b-2) (z:=b-1) (p:=2) (by omega) (by omega)
    (by omega) (by decide) 2 (2*t+1)
  rw [show kind b (b-2)=.mid by unfold kind;(repeat' split) <;> first | rfl | omega,
      show kind b (b-1)=.high by unfold kind;(repeat' split) <;> first | rfl | omega,
      (values t).2.2.1] at c
  apply listed
  apply (countHead c (b-1) (b-1) (b-2) (b-2)).change
  intro w
  rw [ordinaryHead hb (by omega) (by omega)]
  simp [show ¬b-1+1<b by omega,show 0<b-2 by omega]

theorem between (hb : 4≤b) (hx : 0<x) (hz : x+2<b) (t : Nat) :
    Card (Listed b t x (x+1)) (4*inner t) := by
  have c := countFree (b:=b) (x:=x) (z:=x+1) (p:=2) (by omega) (by omega)
    (by omega) (by decide) 2 (2*t+1)
  rw [show kind b x=.mid by unfold kind;(repeat' split) <;> first | rfl | omega,
      show kind b (x+1)=.mid by unfold kind;(repeat' split) <;> first | rfl | omega,
      (values t).2.1] at c
  apply listed
  apply (fourHeads (x:=x) (z:=x+1) (by omega) c).change
  intro w
  rw [ordinaryHead hb (by omega) rfl]
  simp only [hx,hz,true_and]

theorem specialLow (t : Nat) : Card (Listed 4 t 0 2) (low4 t) := by
  have c := countFree (b:=4) (x:=0) (z:=2) (p:=3) (by decide) (by decide)
    (by decide) (by decide) 0 (2*t+1)
  rw [show kind 4 0=.low by rfl,show kind 4 2=.mid by rfl,(values t).2.2.2.1] at c
  apply listed
  apply (countHead c 3 1 1 3).change
  intro w
  rw [additional (by decide) (by decide) (by decide) (by decide)];simp

theorem specialHigh (t : Nat) : Card (Listed 4 t 1 3) (high4 t) := by
  have c := countFree (b:=4) (x:=1) (z:=3) (p:=1) (by decide) (by decide)
    (by decide) (by decide) 1 (2*t+1)
  rw [show kind 4 1=.mid by rfl,show kind 4 3=.high by rfl,(values t).2.2.2.2] at c
  apply listed
  apply (countHead c 0 2 2 0).change
  intro w
  rw [additional (by decide) (by decide) (by decide) (by decide)];simp

def Interior (b t k : Nat) (a : Record) :=
  ∃ x,0<x ∧ x≤k ∧ Listed b t x (x+1) a

theorem interiors (hb : 4≤b) (t k : Nat) (hx : k+2<b) :
    Card (Interior b t k) (k*(4*inner t)) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    apply Card.empty
    rintro a ⟨x,j,g,_⟩;omega
  | succ k ih =>
    have s := (ih (by omega)).union (between hb (by omega) hx t) (by
      rintro a ⟨x,h,g,z,_⟩ ⟨e,_⟩;omega)
    rw [Nat.succ_mul]
    apply s.change
    intro a
    constructor
    · rintro (⟨x,l,r,f⟩|h)
      · exact ⟨x,l,by omega,f⟩
      exact ⟨k+1,by omega,by omega,h⟩
    rintro ⟨x,l,r,f⟩
    by_cases e : x=k+1
    · subst x;exact .inr f
    exact .inl ⟨x,l,by omega,f⟩

#print axioms interiors
end Ribbon.Farey.AltCount
