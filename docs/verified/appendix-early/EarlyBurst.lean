import EarlyQuartet

/-!
After four doublings, position j carries twice over a digit of the
first palindrome. Delay f is always zero at the outer boundary.
-/
namespace FourPhase.Early
open Orbit Prefix

def twice (f : Seq) := adj (adj f)
def carry2 (f : Seq) : Seq := fun j => twice f j / 2
def rem2 (f : Seq) : Seq := fun j => twice f j % 2

theorem prev (f : Seq) (i : Nat) :
    twice f i = f i + 2*delay f i + delay (delay f) i := by
  cases i with
  | zero => rfl
  | succ i => simp only [twice,adj,delay]; omega

theorem delayed {f : Seq} (b : Bits f) : Bits (delay f) := by
  intro j
  cases j with
  | zero => exact Nat.zero_le 1
  | succ j => exact b j

theorem cap2 {f : Seq} (b : Bits (adj f)) (j : Nat) : twice f j ≤ 2 := by
  have := b j
  have := delayed b j
  change adj f j + delay (adj f) j ≤ 2
  omega

theorem carry_bit {f : Seq} (b : Bits (adj f)) : Bits (carry2 f) := by
  intro j
  have := cap2 b j
  unfold carry2
  omega

variable {n : Nat}

theorem eighth (p : 0 < n) (h : Four n) (u : Clean (n4 n)) (j : Nat) :
    q (n7 n) j = 10*rem2 (x n) j + delay (carry2 (x n)) j + carry2 (x n) (j+1) := by
  have a := (spacing p h).mp u
  have b := carry_bit a
  have z := seventh p h u
  have v := fixed (n:=n6 n) b (fun j => by
    have k := cap2 a j
    rw [z]; change _ ≤ 5*twice (x n) j ∧ 5*twice (x n) j ≤ _
    unfold carry2
    omega)
  have g : δ (n6 n) = 0 := by
    rw [v.growth (pos_step p 6)]
    change x n 0 / 2 = 0
    rw [front_one p h.1 (at_four p h).1]
  have r := v.sides j
  rw [g,Nat.add_zero j,z] at r
  change 5*twice (x n) j + _ = 10*_+_ ∧ 5*twice (x n) j + _ = 10*_+_ at r
  have t : 5*twice (x n) j = 10*carry2 (x n) j + 5*rem2 (x n) j := by
    unfold carry2 rem2; omega
  change x (next (n6 n)) j + y (next (n6 n)) j = _
  omega

theorem ninth (p : 0 < n) (h : Four n) (u : Clean (n4 n)) :
    let f := x n
    let a := rem2 f
    let d := carry2 f
    (∀ j, x (n8 n) j = delay d j + d (j+1) + delay a j) ∧
    y (n8 n) 0 = 1 ∧
    (∀ j, y (n8 n) (j+1) = delay d j + d (j+1) + a (j+1)) := by
  have t := eighth p h u
  have a := carry_bit ((spacing p h).mp u)
  have v := fixed (n:=n7 n) (d:=rem2 (x n))
    (fun j => by unfold rem2; omega) (fun j => by
      rw [t]
      have := a (j+1)
      have := delayed a j
      omega)
  have g : δ (n7 n) = 1 := by
    rw [v.growth (pos_step p 7)]
    change x n 0 % 2 = 1
    rw [front_one p h.1 (at_four p h).1]
  refine ⟨?_,(end_carry (n:=n7 n) (pos_step p 7)).2 g,?_⟩
  · intro j
    have r := (v.sides j).1
    rw [t] at r
    change x (next (n7 n)) j = _
    omega
  · intro j
    have r := (v.sides j).2
    rw [t,g] at r
    change y (next (n7 n)) (j+1) = _
    omega

#print axioms FourPhase.Early.eighth
#print axioms FourPhase.Early.ninth
end FourPhase.Early
