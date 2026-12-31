import DecimalDawn

namespace DecimalRead.Pulse
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Read m bits of the p-bit word w, starting at offset j and wrapping
at the end. Leading zeroes count towards p. -/
def cyclic (p w j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (w/2^(p-1-j%p)%2)*2^n + cyclic p w (j+1) n

theorem cut (x i j : Nat) :
    bits x (i+j) = bits x i * 2^j + bits (O x i) j := by
  induction i generalizing x with
  | zero => simp [bits,O,Ordinary.orbit]
  | succ i ih =>
    rw [Nat.succ_add,bits.eq_2,bits.eq_2 x i,ih,along,Nat.pow_add,
      Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem firstBits (x : Nat) (h : k≤n) : bits x n / 2^(n-k) = bits x k := by
  have e := cut x k (n-k)
  rw [Nat.add_sub_of_le h] at e
  have t := bounded (O x k) (n-k)
  rw [e,Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt t,Nat.zero_add]

def scan (p w n v : Nat) : Bool :=
  each p (fun i => let z := cyclic p w i n
                   z/2^(n-min n 10) != 554/2^(10-min n 10) || z == v)

def Excludes (p w n : Nat) := ∀ x, 0<x → Visit x → G x=1 →
  ∀ i, i<p → bits x n ≠ cyclic p w i n

def Exact (p w n : Nat) := Excludes p w (n+1) ∧
    ∃ x i, 0<x ∧ Visit x ∧ G x=1 ∧ i<p ∧ bits x n=cyclic p w i n

theorem rule (s : scan p w n v=true) (exc : ∀ x, 0<x → Visit x → G x=1 → bits x n ≠ v) :
    Excludes p w n := by
  intro x hx h d i hi f
  have ok := extract s hi
  have e := firstBits x (Nat.min_le_right n 10)
  rw [gain_hit hx h d] at e
  simp only [←f,firstBits x (Nat.min_le_left n 10),e.symm,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at ok
  exact exc x hx h d (ok.resolve_left (by simp))

theorem short (s : scan p w n (2^n)=true) : Excludes p w n :=
  rule s (fun x _ _ _ => Nat.ne_of_lt (bounded x n))

/-- Every late hit can match n bits at some phase, but not n+1 bits
at any phase. Existence of such a hit is proved in DawnExamples. -/
def Late (p w n : Nat) := ∀ x t, 0<x → 28≤t → Visit (O x t) → G (O x t)=1 →
  (∀ i, i<p → bits (O x t) (n+1) ≠ cyclic p w i (n+1)) ∧
    ∃ i, i<p ∧ bits (O x t) n = cyclic p w i n

theorem later (len : n<35) (phase : j<p)
    (attains : 18611475794 / 2^(35-n) = cyclic p w j n)
    (fails : each p (fun i =>
      18611475794 / 2^(35-(n+1)) != cyclic p w i (n+1)) = true) : Late p w n := by
  intro x t hx age h d
  have b := (Back.late_record hx age h d).1
  refine ⟨fun i hi => ?_, j,phase, ?_⟩
  · rw [←firstBits _ (show n+1≤35 by omega),b]
    have a := extract fails hi
    exact bne_iff_ne.mp a
  rw [←firstBits _ (show n≤35 by omega),b,attains]

end DecimalRead.Pulse
