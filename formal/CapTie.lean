import CapLane

/-! A suffix criterion for when unequal inputs split the carry outputs.
The first tape bit read by the automaton is the last quiet time. -/
namespace MersenneRate.Cap
open FourPair
set_option maxHeartbeats 2000000
variable {b t r P C B x y u v z S T a f h d i j k l m n : Nat}
variable {p q : Port} {X Y : Frame}

def Tie (P B z S T : Nat) : Prop :=
  (S+1=P ∧ P≤T ∧ T<2*P ∧ B≤z+P) ∨
  (S=P ∧ 2*P≤T ∧ T<3*P ∧ z<P)

/-- Eliminate the unknown initial sum using the carry out of the low
bits and an all-ones or all-zeros condition on the remaining high bits. -/
theorem tie_arith (hp : P≤B) (hz : z<B) (eq : z+B*S=P*x+T) :
    (x+2=B ∧ P≤T ∧ T<3*P) ↔ Tie P B z S T := by
  have minus (h : S+1=P) : B*S+B=P*B := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, h, Nat.mul_comm]
  have same (h : S=P) : B*S=P*B := by rw [h,Nat.mul_comm]
  constructor
  · rintro ⟨ex,lo,hi⟩
    have et := congrArg (fun w => P*w) ex
    simp only [Nat.mul_add,Nat.mul_comm P 2] at et
    have loS : P≤S+1 := by
      apply Nat.le_of_not_lt
      intro hd
      have g := Nat.mul_le_mul_left B (show S+2≤P by omega)
      rw [Nat.mul_add,Nat.mul_comm B 2,Nat.mul_comm B P] at g
      omega
    have hiS : S≤P := by
      apply Nat.le_of_not_lt
      intro hd
      have g := Nat.mul_le_mul_left B (show P+1≤S by omega)
      rw [Nat.mul_succ,Nat.mul_comm B P] at g
      omega
    rcases (show S+1=P ∨ S=P by omega) with h|h
    · have := minus h
      left; omega
    · have := same h
      right; omega
  · intro tie
    have aux : P*x+P<P*B ∧ P*B<P*x+3*P := by
      rcases tie with ⟨h,_⟩|⟨h,_⟩
      · have := minus h; omega
      · have := same h; omega
    have lo : x+1<B := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left P h
      rw [Nat.mul_succ] at this
      omega
    have hi : B<x+3 := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left P h
      rw [Nat.mul_add,Nat.mul_comm P 3] at this
      omega
    unfold Tie at tie
    omega

theorem rangeBit (d : Nat) (bit : d/P≤1) (pos : 0<P) :
    d<2*P ∧ (d/P=0 → d<P) ∧ (d/P=1 → P≤d) := by
  have q := Nat.mod_add_div d P
  have lo := Nat.mod_lt d pos
  have nonneg := Nat.zero_le (d/P)
  rcases (show d/P=0 ∨ d/P=1 by omega) with e|e <;>
    rw [e] at q ⊢ <;> simp only [Nat.mul_zero,Nat.mul_one] at q <;> omega

theorem twoBits (x y : Nat) (bits : x/P≤1 ∧ y/P≤1) (pos : 0<P)
    (dif : x/P≠y/P) : P≤x+y ∧ x+y+1<3*P := by
  have nn := Nat.zero_le (x/P)
  have nn' := Nat.zero_le (y/P)
  have := rangeBit x bits.1 pos
  have := rangeBit y bits.2 pos
  omega

theorem splitGate (g : Gate b x a f h d) :
    (a≠d → a=h ∧ d=f) ∧ (h≠f → (a≠d ↔ x+1=b)) := by
  unfold Gate Out at g
  omega

/-- The local guard for each bit. The carry out of the comparison
sum and the unread bits of z decide both directions of the test. -/
theorem tie_rule (w : Lane b x u (t+1) a f h d) (e : z+b*i=u+j)
    (base : 2^(t+1)≤b+1) (hz : z<b) (bits : i≤1 ∧ j≤1) :
    (a/2^t ≠ d/2^t →
      a/2^t=h/2^t ∧ d/2^t=f/2^t) ∧
    (h/2^t ≠ f/2^t →
      (a/2^t ≠ d/2^t ↔ Tie (2^(t+1)) (b+1) z (a+d+i) (a+d+i+h+f+j))) := by
  obtain ⟨v,g,_⟩ := first w
  obtain ⟨aa,ff,hh,dd⟩ := g.bits
  have aux := tie_arith base (show z<b+1 by omega) (high_sum w e)
  obtain ⟨same,iffTie⟩ := splitGate g
  refine ⟨same,?_⟩
  intro mixed
  have htt := iffTie mixed
  rw [←aux]
  constructor
  · intro split
    have he := htt.mp split
    have := twoBits a d ⟨aa,dd⟩ (Nat.two_pow_pos t) split
    have := twoBits h f ⟨hh,ff⟩ (Nat.two_pow_pos t) mixed
    rw [Nat.pow_succ]
    omega
  · intro hyp
    exact htt.mpr (by omega)

end MersenneRate.Cap
