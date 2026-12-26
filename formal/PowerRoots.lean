import MiddleDigits

/-!
A prefix of six opposite sums forces every positive-time ancestor of
the next value to arrive in one step. The arithmetic applies in all
bases with 2 ≤ h < b. The power-of-two construction uses h=b/2.
-/
namespace PowerRoots
open Middle
variable {b : Nat} (hb : 1 < b)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def Col (b q h c H C y x : Nat) : Prop :=
  q ≤ 2*b-2 ∧ h ≤ 1 ∧ c ≤ 1 ∧ H ≤ 1 ∧ C ≤ 1 ∧ y < b ∧ x < b ∧
  ((h=0 ∧ q+H=y) ∨ (h=1 ∧ q+H=b+y)) ∧
  ((C=0 ∧ q+c=x) ∨ (C=1 ∧ q+c=b+x))

theorem col {n j : Nat} (len : j < width hb n) :
    Col b (pair hb n j) (upper hb n j) (lower hb n j)
      (upper hb n (j+1)) (lower hb n (j+1))
      (high hb (next b n) (j+upper hb n 0)) (low hb (next b n) j) := by
  have lowEq : pair hb n j + lower hb n j =
      b*lower hb n (j+1) + low hb (next b n) j := column hb n j
  have hiEq := high_column hb n j len
  have a : upper hb n j ≤ 1 := bit_bound hb _ _
  have c : lower hb n (j+1) ≤ 1 := bit_bound hb _ _
  refine ⟨?_,a,bit_bound hb _ _,bit_bound hb _ _,c,small hb _ _,small hb _ _,?_,?_⟩
  · have x : low hb n j < b := small hb _ _
    have y : high hb n j < b := small hb _ _
    unfold pair
    omega
  · rcases (show upper hb n j = 0 ∨ upper hb n j = 1 by omega) with h|h <;>
      simp [h] at hiEq ⊢ <;> omega
  · rcases (show lower hb n (j+1) = 0 ∨ lower hb n (j+1) = 1 by omega) with h|h <;>
      simp [h] at lowEq ⊢ <;> omega

theorem determine {q r h c H C U V y x : Nat} (base : 1 < b)
    (a : Col b q h c H C y x) (d : Col b r h c U V y x) :
    q=r ∧ H=U ∧ C=V := by
  unfold Col at *
  omega

theorem same {n m : Nat} (out : next b n = next b m)
    (lead : upper hb n 0 = upper hb m 0) (j : Nat) (jn : j < width hb n)
    (jm : j < width hb m) :
    pair hb n j = pair hb m j ∧ upper hb n (j+1) = upper hb m (j+1) ∧
    lower hb n (j+1) = lower hb m (j+1) := by
  induction j with
  | zero =>
    have e : lower hb n 0 = lower hb m 0 := rfl
    have a := col hb jn
    rw [out,lead,e] at a
    exact determine hb a (col hb jm)
  | succ j ih =>
    obtain ⟨_,u,c⟩ := ih (by omega) (by omega)
    have a := col hb jn
    rw [out,lead,u,c] at a
    exact determine hb a (col hb jm)

def pattern (h x : Nat) : Prop :=
  6 ≤ width hb x ∧ pair hb x 0 = 1 ∧ pair hb x 1 = 0 ∧
    pair hb x 2 = 2*b-2 ∧ pair hb x 3 = 2*b-2 ∧
    pair hb x 4 = h-1 ∧ pair hb x 5 = 0

theorem outFirst {x : Nat} (len : 0 < width hb x) (u : pair hb x 0 = 1) :
    high hb x 0 = 1 ∧ low hb x 0 = 0 := by
  have := leading hb (positive hb len)
  unfold pair at u
  omega

theorem root {h x : Nat} (lo : 2 ≤ h) (hi : h < b) (ok : pattern hb h x) :
    ∀ n, next b n ≠ x := by
  rintro n rfl
  obtain ⟨len,a0,a1,a2,a3,a4,a5⟩ := ok
  obtain ⟨head,tail⟩ := outFirst hb (by omega) a0
  have nn := length_step hb n
  have pos := positive hb (n:=n) (by omega)
  have p : 0 < pair hb n 0 := Nat.lt_of_lt_of_le (leading hb pos) (Nat.le_add_left _ _)
  have z : lower hb n 0 = 0 := rfl
  have c0 := col hb (j:=0) (n:=n) (by omega)
  have g : upper hb n 0 = 1 := by
    unfold Col at c0
    by_cases e : upper hb n 0 = 0
    · rw [e] at c0
      simp only [Nat.zero_add] at c0
      omega
    omega
  have c1 := col hb (j:=1) (n:=n) (by omega)
  have c2 := col hb (j:=2) (n:=n) (by omega)
  have c3 := col hb (j:=3) (n:=n) (by omega)
  have c4 := col hb (j:=4) (n:=n) (by omega)
  simp only [g,z,Col,Nat.reduceAdd] at c0 c1 c2 c3 c4
  unfold pair at a1 a2 a3 a4 a5
  omega

def ends (h y : Nat) : Prop :=
  high hb y 1 = 1 ∧ high hb y 2 = b-1 ∧ high hb y 3 = b-2 ∧ high hb y 4 = h-1 ∧
  low hb y 0 = 1 ∧ low hb y 1 = 0 ∧ low hb y 2 = b-2 ∧ low hb y 3 = b-1

theorem output {h x : Nat} (lo : 2 ≤ h) (hi : h < b) (ok : pattern hb h x) :
    upper hb x 0 = 0 ∧ ends hb h (next b x) := by
  obtain ⟨len,a0,a1,a2,a3,a4,a5⟩ := ok
  have c0 := col hb (j:=0) (n:=x) (by omega)
  have c1 := col hb (j:=1) (n:=x) (by omega)
  have c2 := col hb (j:=2) (n:=x) (by omega)
  have c3 := col hb (j:=3) (n:=x) (by omega)
  have c4 := col hb (j:=4) (n:=x) (by omega)
  have c5 := col hb (j:=5) (n:=x) (by omega)
  have z : lower hb x 0 = 0 := rfl
  have u : upper hb x 0 = 0 := by unfold Col at c0; omega
  refine ⟨u,?_⟩
  simp only [u,z,a0,a1,a2,a3,a4,a5,Col,Nat.reduceAdd] at c0 c1 c2 c3 c4 c5
  unfold ends
  omega

theorem shorter {h y : Nat} (lo : 2 ≤ h) (hi : h < b) (ok : ends hb h y)
    (len : 6 ≤ width hb y) {n : Nat} (out : next b n = y) : upper hb n 0 = 0 := by
  have nn := length_step hb n
  rw [out] at nn
  have c0 := col hb (j:=0) (n:=n) (by omega)
  have c1 := col hb (j:=1) (n:=n) (by omega)
  have c2 := col hb (j:=2) (n:=n) (by omega)
  have c3 := col hb (j:=3) (n:=n) (by omega)
  have z : lower hb n 0 = 0 := rfl
  have a : upper hb n 0 ≤ 1 := bit_bound hb _ _
  by_cases p : upper hb n 0 = 0
  · exact p
  have g : upper hb n 0 = 1 := by omega
  simp only [out,g,z,Col,Nat.reduceAdd] at c0 c1 c2 c3
  unfold ends at ok
  omega

theorem forced {h x n : Nat} (lo : 2 ≤ h) (hi : h < b) (ok : pattern hb h x)
    (out : next b n = next b x) :
    width hb n = width hb x ∧ pattern hb h n := by
  obtain ⟨u,e⟩ := output hb lo hi ok
  have px := positive hb (n:=x) (by have := ok.1; omega)
  have v := (grows hb x px).1
  rw [u,Nat.add_zero] at v
  have len : 6 ≤ width hb (next b x) := by rw [v]; exact ok.1
  have nn := length_step hb n
  rw [out] at nn
  have r := shorter hb lo hi e len out
  have wn := (grows hb n (positive hb (by omega))).1
  rw [out,r,Nat.add_zero,v] at wn
  have a (j : Nat) (small : j < 6) : pair hb n j = pair hb x j :=
    (same hb out (r.trans u.symm) j (by omega) (by omega)).1
  refine ⟨wn.symm,?_⟩
  unfold pattern
  rw [← wn,a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),
    a 4 (by decide),a 5 (by decide)]
  exact ok

theorem depth {h x n t : Nat} (lo : 2 ≤ h) (hi : h < b) (ok : pattern hb h x)
    (out : Ordinary.orbit b n t = next b x) : t ≤ 1 := by
  match t with
  | 0 => decide
  | 1 => decide
  | k+2 =>
    have ok' := (forced hb (n:=Ordinary.orbit b n (k+1)) lo hi ok out).2
    exact (root hb lo hi ok' (Ordinary.orbit b n k) rfl).elim

#print axioms root
#print axioms forced
#print axioms depth
end PowerRoots
