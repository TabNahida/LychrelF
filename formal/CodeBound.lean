import CodeConstant

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

variable {a b c e : Nat → Nat} {g h : Nat → Gate} {v : Nat → Int}

/-- A positive integer discrepancy cannot stay bounded. At least one
    of any two consecutive transitions must make strict progress. -/
theorem larger (p : Trail a b g) (u : ∀ r, Bits g r-Bits h r=D*v r-v (r+1))
    (i : Nat) (x : 0<v i) : v i+1≤v (i+2) := by
  have z := two_blocks p 1 (by decide) i
  have A := u i
  have B := u (i+1)
  rw [show i+1+1=i+2 by omega] at B
  have f := bit_bound g i
  have j := bit_bound g (i+1)
  have m := bit_bound h i
  have n := bit_bound h (i+1)
  simp only [edge,D,show ¬ (1:Nat)=0 by decide,ite_false] at z A B f j m n
  by_cases t : Bits g i=4294967296-1
  · have a := z t
    omega
  omega

theorem nonpositive (p : Trail a b g) (u : ∀ r, Bits g r-Bits h r=D*v r-v (r+1))
    {K : Int} (bounded : ∀ t, v t≤K) (i : Nat) : v i≤0 := by
  by_cases z : v i≤0
  · exact z
  have step (n : Nat) : (n:Int)<v (i+2*n) := by
    induction n with
    | zero => simpa using (show 0<v i by omega)
    | succ n ih =>
      rw [show i+2*(n+1)=i+2*n+2 by omega]
      have f := larger p u (i+2*n) (by omega)
      omega
  have a := step K.toNat
  have e := bounded (i+2*K.toNat)
  omega

/-- Equality in the circle code is equivalent to a bounded integral
    discrepancy. No extension to negative time is assumed. -/
def Congruent (b e : Nat → Nat) : Prop :=
  ∃ (v : Nat → Int) (K : Int), (∀ r, -K≤v r ∧ v r≤K) ∧
    ∀ r, Beta b r-Beta e r=D*v r-v (r+1)

def difference (a c : Nat → Nat) (r : Nat) : Int := (a (53*r):Int)-(c (53*r):Int)

theorem error_eq (p : Trail a b g) (q : Trail c e h) (r : Nat) :
    Beta b r-Beta e r =
      D*difference a c r-difference a c (r+1)+(Bits g r-Bits h r) := by
  have f := block_step p r
  have m := block_step q r
  unfold difference D at *
  omega

theorem difference_bound (p : Trail a b g) (q : Trail c e h) (r : Nat) :
    -18≤difference a c r ∧ difference a c r≤18 := by
  have u := first_bound p r
  have h := first_bound q r
  unfold difference
  omega

theorem integral_test (p : Trail a b g) (q : Trail c e h) :
    Congruent b e ↔ ∀ r, EqualBits g h cycle (53*r) := by
  constructor
  · rintro ⟨v,K,A,B⟩
    let w (i : Nat) := v i-difference a c i
    have u (r : Nat) : Bits g r-Bits h r=D*w r-w (r+1) := by
      have i := B r
      rw [error_eq p q] at i
      unfold w D at *
      omega
    have t (r : Nat) : Bits h r-Bits g r=D*(-w r)-(-w (r+1)) := by
      have l := u r
      unfold D at *
      omega
    have j := nonpositive p u (K:=K+18) (fun r => by
      have l := difference_bound p q r
      have o := A r
      unfold w;omega)
    have k := nonpositive q (v:=fun i => -w i) t (K:=K+18) (fun r => by
      have l := difference_bound p q r
      have o := A r
      unfold w;omega)
    intro r
    apply bit_split
    change Bits g r=Bits h r
    have z := u r
    have l := j r
    have m := j (r+1)
    have n := k r
    have o := k (r+1)
    unfold D at z
    omega
  intro i
  refine ⟨difference a c,18,difference_bound p q,fun r => ?_⟩
  have f : Bits g r=Bits h r := bit_pack (i r)
  rw [error_eq p q,f,Int.sub_self,Int.add_zero]

end DecimalCoding
