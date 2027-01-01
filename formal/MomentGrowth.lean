import MomentRate
import NineOrbit

/-! Sharper rational growth bounds on the unchanged two graphs. Keep an explicit factor in reserve for passing to roots. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open PellMiddle (tally)
open Nine (reaches gap count)

def power (L : Nat) :=
  if L%2=0 then 61547*L/100000-8 else 60537*L/100000-8

def rarity (L : Nat) :=
  max 1 (if L%2=0 then 39547*L/300000-5 else 38537*L/300000-5)

def factor (L : Nat) := if L%2=0 then 26 else 13

theorem budget {L : Nat} (l : 45≤L) :
    1≤rarity L ∧ 25*(3*rarity L+6)+11*depth L≤25*power L := by
  unfold rarity power depth
  split <;> omega

set_option exponentiation.threshold 50000 in
theorem round {p b c h a n M E B : Nat} (pos : 0<b)
    (first : B^100*10^h ≤ c^100) (rate : b^50000*10^a ≤ p^50000)
    (len : 50000*E≤h*500+a*n) (large : p^n*c ≤ b^n*M) :
    B*10^E ≤ M := by
  have init : B^50000*10^(h*500)≤c^50000 := by
    have e := Nat.pow_le_pow_left first 500
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul c] at e
    rw [Nat.pow_mul 10 h];exact e
  apply monotone_pow (k:=50000) _ (by decide)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos pos : 0<b^n) (n:=50000))
  rw [←Nat.mul_pow (b^n) M]
  apply Nat.le_trans _ (Nat.pow_le_pow_left large _)
  calc
    _ = (b^50000)^n*(B^50000*10^(50000*E)) := by
      rw [Nat.mul_pow B,←Nat.pow_mul b,←Nat.pow_mul b,Nat.mul_comm n 50000,
        ←Nat.pow_mul 10,Nat.mul_comm E 50000]
    _ ≤ (b^50000)^n*(B^50000*10^(h*500+a*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) len))
    _ = (b^50000*10^a)^n*(B^50000*10^(h*500)) := by
      rw [Nat.pow_add,Nat.mul_pow,←Nat.pow_mul 10 a n];ac_rfl
    _ ≤ (p^50000)^n*c^50000 := Nat.mul_le_mul (Nat.pow_le_pow_left rate _) init
    _ = (p^n*c)^50000 := by
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 50000 n]

theorem even_rate : 10000^50000*10^61547≤170193^50000 := by decide +kernel
theorem odd_rate : 1000^50000*10^60537≤16246^50000 := by decide +kernel

#print axioms round
#print axioms even_rate
#print axioms odd_rate
end DecimalMoment
