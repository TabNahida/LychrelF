import StripPadded

/-! A marked output in an arbitrary growth record. A graph is indexed
    by addition times and has arbitrary vertex numbers on each layer. -/
namespace DecimalMark
open DecimalStrip (Gate Cell cut factor O ten)
open Middle (pair next high low)
set_option maxHeartbeats 1400000
variable {x y j k t m n a b p r q h l i u v : Nat} {s z : Gate}

abbrev Sum (x j t : Nat) := pair ten (O x t) j
abbrev Tag (x j t : Nat) := cut (O x t) j
abbrev Arc := Nat → Nat → Nat → Gate → Prop
abbrev Filter := Nat → Nat → Nat → Prop

def Marked (x m : Nat) : Prop := O x (m+1)=Ordinary.rev 10 (O x (m+1))

/-- Only outward column zero has the leading-digit tests. The digit
    equality applies only at marked time m. -/
def Legal (m j t d : Nat) (s z : Gate) (q r : Nat) :=
  s.good d ∧ z.good d ∧ ∃ h l, Cell d s z q h l ∧ r=h+l ∧
    (j=0 → 0<q ∧ 0<h) ∧ (t=m → h=l)

theorem bound (x j t : Nat) : Sum x j t≤18 := by
  have a : low ten (O x t) j<10 := Middle.small ten _ _
  have b : high ten (O x t) j<10 := Middle.small ten _ _
  unfold Sum pair
  omega

theorem origin (pos : 0<x) (t : Nat) : Tag x 0 t=⟨1,0⟩ := by
  have d := Middle.grows ten (O x t) (DecimalStrip.pos pos t)
  have e := Middle.bit ten (n:=O x t) (j:=0)
  unfold Tag cut
  rcases e with e | e
  · simp [e,Middle.lower,Middle.carry]
  · simp [e,d.2 e,Middle.lower,Middle.carry]

theorem local_step (pos : 0<x) (a : Marked x m) (t j : Nat) :
    Legal m j t (factor (O x t)) (Tag x j t) (Tag x (j+1) t)
      (Sum x j t) (Sum x j (t+1)) := by
  have h := DecimalStrip.pos pos t
  refine ⟨DecimalStrip.valid _ _,DecimalStrip.valid _ _,_,_,
    DecimalStrip.full_cell h j,?_,?_,?_⟩
  · change low ten (next 10 (O x t)) j+high ten (next 10 (O x t)) j=_
    rw [Nat.add_comm]
  · intro r
    subst j
    have e := Middle.leading ten h
    have g := Middle.leading ten (DecimalStrip.pos pos (t+1))
    change 0<high ten (next 10 (O x t)) 0 at g
    unfold Sum pair
    omega
  · intro r
    subst t
    exact congrArg (fun w => Middle.atPos w j)
      ((Ordinary.palindrome ten _).mp a).symm

def Start : Arc := fun _ i k s => i=0 ∧ k=0 ∧ s=⟨1,0⟩

def Tracks (G : Arc) (x j a b : Nat) (v : Nat → Nat) :=
  ∀ t, a≤t → t<b → G t (v t) (v (t+1)) (Tag x j t)

theorem beginAt (pos : 0<x) (a b : Nat) :
    Tracks Start x 0 a b (fun _ => 0) :=
  fun t _ _ => ⟨rfl,rfl,origin pos t⟩

/-- On a flat palindrome all incoming sums are digits. The statement
    includes every padded position, so case splits have ten children. -/
theorem digit (pos : 0<x) (a : Marked x m) (d : factor (O x m)=1) (j : Nat) :
    Tag x (j+1) m=⟨1,0⟩ ∧ Sum x j m=high ten (O x (m+1)) j ∧ Sum x j m≤9 := by
  have f : ∀ i, Tag x i m=⟨1,0⟩ → Tag x (i+1) m=⟨1,0⟩ ∧
      Sum x i m=high ten (O x (m+1)) i ∧ Sum x i m≤9 := by
    intro i e
    have z := DecimalStrip.full_cell (DecimalStrip.pos pos m) i
    have v := DecimalStrip.valid (O x m) (i+1)
    have y : high ten (next 10 (O x m)) i=low ten (next 10 (O x m)) i :=
      congrArg (fun w => Middle.atPos w i) ((Ordinary.palindrome ten _).mp a).symm
    unfold Tag at e
    rw [d,e] at z
    rw [d] at v
    obtain ⟨_,h,_,u,w⟩ := z
    obtain ⟨r,b⟩ := v
    change cut (O x m) (i+1)=⟨1,0⟩ ∧
      pair ten (O x m) i=high ten (next 10 (O x m)) i ∧ pair ten (O x m) i≤9
    refine ⟨DecimalStrip.equal_gate ?_ ?_,?_,?_⟩ <;> dsimp at * <;> omega
  induction j with
  | zero => exact f _ (origin pos m)
  | succ j ih => exact f _ ih.1

/-- At the marked input each vertex can have its own allowed sums,
    derived from a prefix proved necessary by a previous round. -/
abbrev Choice := Nat → Nat → Prop

def Branch (x m j i : Nat) (C : Choice) :=
  Marked x m ∧ C i (Sum x j m)

end DecimalMark
