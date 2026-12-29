import DecimalStrip
import EndAgreement

/-! Evaluate the same cuts using quotients, avoiding an expansion
of every digit of every intermediate input during proof checking. -/
namespace DecimalStrip.Fast
open Coded
open Middle (next)
set_option maxHeartbeats 700000
variable {x k : Nat}

def measure (x : Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => if x < 10^(a+2^n-1) then measure x n a else measure x n (a+2^n)

theorem correct (n a : Nat) (lo : a≤W x) (hi : W x<a+2^n) :
    measure x n a=W x := by
  induction n generalizing a with
  | zero => rw [measure]; rw [Nat.pow_zero] at hi; omega
  | succ n ih =>
    rw [measure]
    rw [Nat.pow_succ] at hi
    split
    · rename_i h
      have := Middle.length_limit ten h
      have up : W x≤a+2^n-1 := this
      have p : 0<2^n := Nat.pow_pos (by decide)
      -- Width equal to the midpoint belongs to the right half.
      exact ih _ lo (by omega)
    · rename_i h
      have q : a+2^n≤W x := by
        by_cases u : W x<a+2^n
        · exact False.elim (h (Nat.lt_of_lt_of_le (Middle.within ten x)
            (Nat.pow_le_pow_right (by decide) (by unfold W at u; omega))))
        omega
      exact ih _ q (by omega)

def size (x : Nat) := if x < 10^256 then measure x 9 0 else W x

theorem size_eq (x : Nat) : W x=size x := by
  unfold size
  split
  · rename_i h
    have b : W x≤256 := Middle.length_limit ten h
    exact (correct 9 0 (Nat.zero_le _) (by change W x<512; omega)).symm
  · rfl

def advance (x : Nat) :=
  if size x ≤ 256 then x+RunCertificate.fixedReverse 10 8 (size x) x else next 10 x

theorem advance_eq (x : Nat) : next 10 x=advance x := by
  unfold advance
  split
  · rename_i h
    have e : (digits ten x).reverse.length=size x := by
      rw [List.length_reverse,←size_eq]; rfl
    have v : value (digits ten x).reverse=x := by
      rw [value,List.reverse_reverse]
      exact (EndpointGrowth.standard_form ten x).1
    have r := RunCertificate.fixed_correct ten (d:=8) (w:=size x) h _ e
    rw [v,List.reverse_reverse] at r
    unfold next
    rw [r,Ordinary.reversal ten]
  · rfl

theorem suffix (w : Word 10) (i : Nat) :
    fromLow (w.drop i)=fromLow w/10^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := Middle.split w i
    have p := Middle.small ten w i
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,←ih]
    omega

theorem digit (w : Word 10) (i : Nat) :
    Middle.atPos w i=fromLow w/10^i%10 := by
  rw [←suffix]
  have a := Middle.split w i
  have p := Middle.small ten w i
  omega

def bit (x j : Nat) :=
  let y := advance x
  y/10^j - (x/10^j+(y-x)/10^j)

theorem bit_eq (x j : Nat) :
    Middle.carry (digits ten x) j=bit x j := by
  have e := Middle.tail_eq ten x j
  rw [suffix,suffix,suffix,(EndpointGrowth.standard_form ten x).1,
      (EndpointGrowth.standard_form ten _).1] at e
  have r : fromLow (digits ten x).reverse = next 10 x-x := by
    rw [next,Ordinary.reversal ten,Nat.add_sub_cancel_left]; rfl
  rw [r,advance_eq] at e
  unfold bit
  dsimp only
  omega

theorem high_eq (x j : Nat) :
    Middle.high ten x j=(advance x-x)/10^j%10 := by
  unfold Middle.high
  rw [digit,←advance_eq,next,Ordinary.reversal ten,Nat.add_sub_cancel_left]
  rfl

theorem low_eq (x j : Nat) :
    Middle.low ten x j=x/10^j%10 := by
  unfold Middle.low
  rw [digit,(EndpointGrowth.standard_form ten x).1]

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => advance (orbit x n)

theorem orbit_eq (x n : Nat) : O x n=orbit x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change next 10 (O x n) = advance (orbit x n)
    rw [ih,advance_eq]

def gate (x j : Nat) : Gate :=
  let n := size x
  let y := advance x
  ⟨(if bit x n=1 then (advance y-y)/10^j%10 else 0)+1-bit x (n-j), bit x j⟩

def log (x j n : Nat) := (List.range n).map fun i =>
  let y := orbit x i
  (if bit y (size y)=1 then 10 else 1,gate y j,gate y (j+2))

def q (x i : Nat) := x/10^i%10+(advance x-x)/10^i%10

def first (x j : Nat) : Pair := ⟨q (advance x) j,q (advance x) (j+1)⟩

theorem gate_eq (x j : Nat) : cut x j = gate x j := by
  simp only [cut,Middle.upper,Middle.lower,Nat.sub_zero,bit_eq,high_eq,
    advance_eq,←show W x=Middle.width ten x from rfl,size_eq,gate]

theorem log_eq (x j n : Nat) : readings x j n = log x j n := by
  simp only [readings,observed,gate_eq,orbit_eq,factor,Middle.upper,Nat.sub_zero,
    bit_eq,size_eq,log]

theorem first_eq (x j : Nat) : X x j 1=first x j := by
  change sums (next 10 x) j=_
  simp only [sums,Middle.pair,high_eq,low_eq,advance_eq,first,q]

end DecimalStrip.Fast
