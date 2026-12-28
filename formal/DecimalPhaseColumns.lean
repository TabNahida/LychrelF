import DecimalPhaseChecks
import CopyColumns

/-!
Arithmetic interpretation of the three local tests. Digits outside
a finite word are zero, so the two ends can cross the center.
-/
namespace DecimalPhase
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (next pair low high upper lower)
set_option maxHeartbeats 800000

abbrev A (x : Nat) := pair ten x 0
abbrev B (x : Nat) := pair ten x 1
abbrev C (x : Nat) := pair ten x 2

theorem carry (x j : Nat) (pos : 0 < x) :
    gain (pair ten x j) (upper ten x (j+1)) = upper ten x j :=
  (highEq x j pos).1.symm

theorem outA {x : Nat} (pos : 0 < x) :
    first (A x) (upper ten x 1) = A (next 10 x) := by
  have h := highEq x 0 pos
  have a := lowEq x 0
  have z : lower ten x 0 = 0 := rfl
  simp only [z,Nat.add_zero] at a
  unfold first A gain
  rw [←h.1, ←a.2, ←h.2]
  rcases Middle.bit ten (n:=x) (j:=0) with e|e
  · simp [e,pair]
  · have one := (Middle.grows ten x pos).2 e
    simp [e,pair,one]

theorem outB {x : Nat} (pos : 0 < x) :
    second (A x) (B x) (upper ten x 2) = B (next 10 x) := by
  have h := highEq x 0 pos
  have k := highEq x 1 pos
  have a := lowEq x 0
  have b := lowEq x 1
  have z : lower ten x 0 = 0 := rfl
  simp only [z,Nat.add_zero] at a
  rw [a.1] at b
  unfold second A B gain
  simp only [←k.1,←h.1,←b.2,←h.2,←k.2]
  rcases Middle.bit ten (n:=x) (j:=0) with e|e <;> simp [e,pair]

theorem outC {x : Nat} (pos : 0 < x) :
    third (A x) (B x) (C x) (upper ten x 3) = C (next 10 x) := by
  have h := highEq x 0 pos
  have k := highEq x 1 pos
  have r := highEq x 2 pos
  have a := lowEq x 0
  have b := lowEq x 1
  have c := lowEq x 2
  have z : lower ten x 0 = 0 := rfl
  simp only [z,Nat.add_zero] at a
  rw [a.1] at b
  rw [b.1] at c
  unfold third A B C gain
  simp only [←r.1,←k.1,←h.1,←c.2,←k.2,←r.2]
  rcases Middle.bit ten (n:=x) (j:=0) with e|e <;> simp [e,pair]

def R1 (i x : Nat) := one i (A x)
def R2 (i x : Nat) := two i (A x) (B x)
def R3 (i x : Nat) := three i (A x) (B x) (C x)

def V1 (i x : Nat) := (i,A x) ∈ oneLive
def V2 (i x : Nat) := (i,A x,B x) ∈ twoLive
def V3 (i x : Nat) := tagged i (A x) (B x) (C x)

def linked (i x y : Nat) := aligned i (A x) (B x) (C x) (A y) (B y) (C y)

theorem level1 {i x : Nat} (small : i < 17) (pos : 0 < x) (g : upper ten x 0 = rise i) :
    law 8 (R1 i x) (R1 (turn i) (next 10 x)) (V1 i x ∧ V1 (turn i) (next 10 x)) := by
  have gt : 0 < A x := Nat.add_pos_right _ (Middle.leading ten pos)
  have r := rank1 small gt (qBound x 0) (hiBound x 1) ((carry x 0 pos).trans g)
  rw [outA pos] at r
  exact r

theorem level2 {i x : Nat} (pos : 0 < x) (g : upper ten x 0 = rise i)
    (v : V1 i x ∧ V1 (turn i) (next 10 x)) :
    law 12 (R2 i x) (R2 (turn i) (next 10 x)) (V2 i x ∧ V2 (turn i) (next 10 x)) := by
  have u : gain (B x) (upper ten x 2) = upper ten x 1 := carry x 1 pos
  have eq : first (A x) (gain (B x) (upper ten x 2)) = A (next 10 x) := by
    rw [u, outA pos]
  have r := rank2 v.1 (qBound x 1) (hiBound x 2)
    (by rw [u]; exact (carry x 0 pos).trans g) (by rw [eq]; exact v.2)
  rw [eq, outB pos] at r
  exact r

theorem level3 {i x : Nat} (pos : 0 < x) (g : upper ten x 0 = rise i)
    (v : V2 i x ∧ V2 (turn i) (next 10 x)) :
    law 12 (R3 i x) (R3 (turn i) (next 10 x)) (linked i x (next 10 x)) := by
  have u : gain (C x) (upper ten x 3) = upper ten x 2 := carry x 2 pos
  have w : gain (B x) (upper ten x 2) = upper ten x 1 := carry x 1 pos
  have eq : first (A x) (gain (B x) (gain (C x) (upper ten x 3))) = A (next 10 x) := by
    rw [u, w, outA pos]
  have sq : second (A x) (B x) (gain (C x) (upper ten x 3)) = B (next 10 x) := by
    rw [u, outB pos]
  have r := rank3 v.1 (qBound x 2) (hiBound x 3)
    (by rw [u,w]; exact (carry x 0 pos).trans g) (by rw [eq,sq]; exact v.2)
  rw [eq, sq, outC pos] at r
  exact r

theorem different {i x : Nat} (pos : 0 < x) (altPhase : i < 2) (t : linked i x (next 10 x)) :
    next 10 x ≠ Ordinary.rev 10 (next 10 x) := by
  have h := t.1.2
  have l : low ten (next 10 x) 0 = A x%10 := (lowEq x 0).2
  intro same
  have equal : low ten (next 10 x) 0 = high ten (next 10 x) 0 :=
    congrArg (fun w => Middle.atPos w 0) ((Ordinary.palindrome ten _).mp same)
  have h' := t.2.1.2
  have a : A (next 10 x) = 17 ∨ A x = 17 := by
    rcases show i = 0 ∨ i = 1 by omega with e|e
    · subst i; exact Or.inl h'
    · subst i; exact Or.inr h
  have m := highEq x 0 pos
  have b := hiBound x 1
  change upper ten x 0 = (A x + upper ten x 1)/10 ∧
    high ten (next 10 x) (0+upper ten x 0) = (A x + upper ten x 1)%10 at m
  rcases a with e|e
  · unfold A pair at e
    omega
  · have one := (Middle.grows ten x pos).2 (by omega)
    omega

end DecimalPhase
