import NineFree
import NineSingle
import NineWindow

/-! Three ways to finish the even graph. At widths zero and one use
the exact empty centre and the literal three-digit test. To add two
more digits in either case, iterate the same graph once more and drop
one pair of prescribed zeros from the conclusion. From width four on,
two fixed pair sums suffice to protect the entire free centre. -/
namespace Nine.Open
open PellMiddle
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def access (x : Node) := (∀ r, 153*10^r*entry 0 x ≤ total (r+4) 0 x) ∧
    entry 1 x ≤ total 1 1 x

theorem nil_case (x : Node) (e : entry 0 x=0 ∧ entry 1 x=0) : access x := by
  simp [access,e]

theorem two_case (x : Node) (u q : Nat)
    (e : entry 0 x=1 ∧ entry 1 x=0) (p : usable x u q) : access x := by
  refine ⟨fun r => ?_,by rw [e.2]; exact Nat.zero_le _⟩
  rw [e.1,Nat.mul_one]
  exact free p r

theorem one_case (x : Node) (s t : Tip)
    (e : entry 0 x=0 ∧ entry 1 x=11)
    (p : s.ok x ∧ t.ok x ∧ s.q ≠ t.q ∧ splits s.q+splits t.q=11) : access x := by
  refine ⟨by simp [e],?_⟩
  rw [e.2]
  exact tips s t p

def factor (r : Nat) :=
  if r < 2 then 1 else if r < 4 then 17 else 153*10^(r-4)

def raw (n : Nat) := 17^n*1831108351686458958070
def exponent (n : Nat) := 123*(58+2*n)/200-8

variable {R : Node → Prop} {x : Node}

theorem weighted (h : ∀ y, R y → Closed 0 21 17 1 R y)
    (u : ∀ y, R y → access y) (e : R x)
    (root : entry 21 x=1831108351686458958070) (r n : Nat) :
    factor r*raw n ≤ total r (21+n) x := by
  have even (j : Nat) : raw j ≤ total 0 (21+j) x := by
    have f := transfer (c:=1) (r:=0) h (show 0 ≤ 21 by decide)
      (fun _ m => by rw [Nat.one_mul]; exact base (h _ m).1) j x e
    rw [Nat.one_mul,root] at f
    exact f
  have odd (j : Nat) : raw j ≤ total 1 (21+j) x := by
    have f := transfer (c:=1) (r:=1) h (show 1 ≤ 21 by decide)
      (fun _ m => by rw [Nat.one_mul]; exact (u _ m).2) j x e
    rw [Nat.one_mul,root] at f
    exact f
  have step : raw (n+1)=17*raw n := by
    rw [raw,raw,Nat.pow_succ]; ac_rfl
  match r with
  | 0 => simpa [factor] using even n
  | 1 => simpa [factor] using odd n
  | 2 =>
    rw [show factor 2=17 by decide,← step]
    exact Nat.le_trans (even (n+1)) (next _ 0)
  | 3 =>
    rw [show factor 3=17 by decide,← step]
    exact Nat.le_trans (odd (n+1)) (next _ 1)
  | r+4 =>
    have f := transfer (c:=153*10^r) (r:=r+4) h (show 0 ≤ 21 by decide)
      (fun _ m => (u _ m).1 r) n x e
    rw [root] at f
    have g : factor (r+4)=153*10^r := by
      unfold factor; rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]
    rw [g]
    exact f

set_option exponentiation.threshold 6000 in
theorem digits (n : Nat) : 10^exponent n ≤ 7938000*raw n := by
  have a : 10^5534 ≤ (7938000*1831108351686458958070)^200 := by decide +kernel
  have b : 10^246 ≤ (17:Nat)^200 := by decide +kernel
  apply (Nat.pow_le_pow_iff_left (by decide : 200 ≠ 0)).mp
  calc
    _ = 10^(exponent n*200) := (Nat.pow_mul ..).symm
    _ ≤ 10^(5534+246*n) :=
      Nat.pow_le_pow_right (by decide) (show exponent n*200 ≤ 5534+246*n by unfold exponent; omega)
    _ = 10^5534*(10^246)^n := by rw [Nat.pow_add,Nat.pow_mul]
    _ ≤ (7938000*1831108351686458958070)^200*((17:Nat)^200)^n :=
      Nat.mul_le_mul a (Nat.pow_le_pow_left b _)
    _ = _ := by
      rw [← Nat.pow_mul 17,Nat.mul_comm 200 n,Nat.pow_mul 17 n,← Nat.mul_pow]
      unfold raw
      ac_rfl

theorem result (h : ∀ y, R y → Closed 0 21 17 1 R y)
    (u : ∀ y, R y → access y) (e : R x) (root : entry 21 x=1831108351686458958070)
    (first : x.states=[1143976384281064]) (r n : Nat) :
    factor r*10^exponent n ≤ tally (58+2*n+r) (reaches (21+n)) := by
  have a := weighted h u e root r n
  have b := frame_count first r (21+n)
  rw [show 2*(21+n)+r+16=58+2*n+r by omega] at b
  apply Nat.le_trans _ b
  apply Nat.le_trans (Nat.mul_le_mul_left _ (digits n))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ a

theorem simple (r : Nat) : 10^(r-2) ≤ factor r := by
  unfold factor
  split
  · rw [show r-2=0 by omega]; decide
  split
  · apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) (show r-2 ≤ 1 by omega))
    decide
  rw [show r-2=2+(r-4) by omega,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

end Nine.Open
