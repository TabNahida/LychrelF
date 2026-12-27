import HalfResult

/-! Exact binary reversal in byte chunks, for kernel reduction of finite orbits. -/
namespace Frontier
open Ordinary (rev revAcc accumulator reversal)
open Coded Middle Half
set_option maxHeartbeats 3500000

def readBits : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, n => n%2*2^i+readBits i (n/2)

theorem split (i j n : Nat) :
    readBits (i+j) n=readBits i n*2^j+readBits j (n/2^i) := by
  induction i generalizing n with
  | zero => simp [readBits]
  | succ i ih =>
    rw [Nat.succ_add,readBits,readBits,ih,Nat.pow_succ',Nat.div_div_eq_div_mul,
      Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem trim (i j n : Nat) (e : n<2^i) :
    readBits (i+j) n=readBits i n*2^j := by
  have z (t) : readBits t 0=0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [readBits,ih]
  rw [split,Nat.div_eq_of_lt e,z,Nat.add_zero]

theorem takeMod (i n : Nat) : readBits i (n%2^i)=readBits i n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [readBits,readBits,Nat.pow_succ',Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,ih]

theorem full (n : Nat) : readBits (width base n) n=rev 2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n;rw [rev,revAcc,dite_eq_right (by omega),width,digits,dite_eq_left rfl];rfl
    rw [width,digits,dite_eq_right h,List.length_cons,readBits,
      rev,revAcc,dite_eq_left ⟨by decide,by omega⟩,accumulator base,
      show 2*0=0 by decide,Nat.zero_add,← reversal base]
    exact congrArg (_+·) (ih (n/2) (Nat.div_lt_self (by omega) (by decide)))

theorem digitsWidth {n : Nat} (p : 0<n) : width base n=n.log2+1 := by
  have lo : n<2^(width base n) := by
    have t := EndpointGrowth.word_bound base (digits base n).reverse
    rw [List.length_reverse,value,List.reverse_reverse,(EndpointGrowth.standard_form base n).1] at t
    exact t
  have h := (Nat.log2_lt (Nat.ne_of_gt p)).mpr lo
  exact Nat.le_antisymm (length_limit base Nat.lt_log2_self) h

/-- Entry i, starting at the low end, reverses the eight bits of i. -/
def lookup := 0xff7fbf3fdf5f9f1fef6faf2fcf4f8f0ff777b737d7579717e767a727c7478707fb7bbb3bdb5b9b1beb6bab2bcb4b8b0bf373b333d3539313e363a323c3438303fd7dbd3ddd5d9d1ded6dad2dcd4d8d0df575b535d5559515e565a525c5458505f979b939d9599919e969a929c9498909f171b131d1519111e161a121c1418101fe7ebe3ede5e9e1eee6eae2ece4e8e0ef676b636d6569616e666a626c6468606fa7aba3ada5a9a1aea6aaa2aca4a8a0af272b232d2529212e262a222c2428202fc7cbc3cdc5c9c1cec6cac2ccc4c8c0cf474b434d4549414e464a424c4448404f878b838d8589818e868a828c8488808f070b030d0509010e060a020c0408000
def byte (n : Nat) := lookup / 2^(8*(n%256)) % 256

set_option maxRecDepth 6000
theorem byteOK (n : Nat) : byte n=readBits 8 n := by
  have t : ∀ m : Fin 256, byte m.val=readBits 8 m.val := by decide +kernel
  have e := t ⟨n%256,Nat.mod_lt n (by decide)⟩
  simp only [byte,Nat.mod_mod] at e
  exact e.trans (takeMod 8 n)

def chunks : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | i+1, n, a => chunks i (n/256) (256*a+byte n)

theorem chunkEq (i n a : Nat) : chunks i n a=a*2^(8*i)+readBits (8*i) n := by
  induction i generalizing n a with
  | zero => simp [chunks,readBits]
  | succ i ih =>
    rw [chunks,ih,Nat.mul_succ,Nat.add_comm (8*i),split,Nat.pow_add,byteOK,
      Nat.add_mul,Nat.mul_comm 256 a,Nat.mul_assoc,Nat.add_assoc]

def flip (n : Nat) :=
  let t := n.log2/8+1
  chunks t n 0 / 2^(8*t-(n.log2+1))

theorem flipOK {n : Nat} (p : 0<n) : flip n=rev 2 n := by
  let t := n.log2/8+1
  have d : width base n≤8*t := by rw [digitsWidth p];unfold t;omega
  have a : n<2^width base n := by rw [digitsWidth p];exact Nat.lt_log2_self
  let j := 8*t-width base n
  have e := trim _ j _ a
  rw [show width base n+j=8*t by unfold j;omega,full] at e
  change chunks t n 0 / 2^(8*t-(n.log2+1))=_
  rw [← digitsWidth p,chunkEq,Nat.zero_mul,Nat.zero_add,e,Nat.mul_div_cancel _ (Nat.two_pow_pos j)]

#print axioms flipOK
end Frontier
