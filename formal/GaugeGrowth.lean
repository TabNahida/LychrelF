import GaugeColumns
import HexLiteral

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Bit r records a possible chronological word, most significant bit first.
Allowing either carry at column two independently at each row is a relaxation. -/
def possible (stop : Nat → Nat → Nat) (gap : Nat) : Nat → Nat → Nat → Nat
  | 0,a,b => stop a b
  | n+1,a,b =>
    let go := fun h =>
      possible stop gap n (one a (up b h)) (two a b h) <<< (up a (up b h) * 2^(gap+n))
    go 0 ||| go 1

theorem covers {stop : Nat → Nat → Nat} {gap : Nat}
    (init : ∀ {x}, 0<x → (stop (A x) (B x)).testBit (bits x gap) = true)
    (hx : 0<x) (n : Nat) :
    (possible stop gap n (A x) (B x)).testBit (bits x (gap+n)) = true := by
  induction n generalizing x with
  | zero => exact init hx
  | succ n ih =>
    have c := ih (pos hx)
    rw [stepA hx,stepB hx,(highEq x 1 hx).1] at c
    have u : G x = up (A x) (up (B x) (upper ten x 2)) := by
      rw [G,(highEq x 0 hx).1,(highEq x 1 hx).1]
      rfl
    rw [possible,show bits x (gap+(n+1)) = G x * 2^(gap+n)+bits (T x) (gap+n) by rfl,u,Nat.testBit_or,Bool.or_eq_true]
    rcases Middle.bit ten (n:=x) (j:=2) with e|e
    · left
      rw [e,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left]
      rw [e] at c
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (Nat.le_add_right _ _),c⟩
    · right
      rw [e,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left]
      rw [e] at c
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (Nat.le_add_right _ _),c⟩

/-- A four-step checkpoint keeps the kernel computation small.
Each row contains 19 masks of 16 bits each. -/
def packed : Nat → Nat
  | 1 => 0x2000200020002000200020002000200020002000200020002000200020003000300010001
  | 2 => 0x400040004000400040004000400040004000c0008000a00020002000a0002000200020002
  | 3 => 0x4000400040004000400040004000400040004000400040004000400040004000400040004
  | 4 => 0x4000400040004000480008000c0008000c004c000400040004000400040004000400040004
  | 5 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010
  | 6 => 0x10003000100010001000100030001000100010001000100010001000100010001000100010
  | 7 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020
  | 8 => 0x20002000200020002000200020002000200020002000200020002000200020002000200020
  | 9 => 0x1000100010001000100010001000100010001080008000800080008000a000800080008000a0
  | 10 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100
  | 11 => 0x200020002000200030001000100030001000100020002000200030001000100030001000100
  | 12 => 0x200020002000200020002000200020002000200020002000200020002000200020002000200
  | 13 => 0x2000200020002000a00020002000200020002000200020002000a0002000200020002000200
  | 14 => 0x400040004000400040004000400040004000400040004000400040004000400040004000400
  | 15 => 0x400040004000400040004000400040004000400040004000400040004000400040004000400
  | 16 => 0x400040004000400040004000400040004000400040004000400040004000400040004000400
  | 17 => 0x400040004000400040004000400040004000400040004000400040004000400040004000400
  | 18 => 0x4000400040004000400040004000400040004800400040004000400040004000400040004800
  | _ => 0

def mid (a b : Nat) := (packed a >>> (16*b)) % 65536

def start (_ _ : Nat) := 1

theorem middle_all :
    each 18 (fun i => each 19 (fun b =>
      possible start 0 4 (i+1) b == mid (i+1) b)) = true := by decide +kernel

theorem middle (hx : 0<x) : (mid (A x) (B x)).testBit (bits x 4) = true := by
  have u := sumPos hx
  have f : A x - 1 < 18 := by have : A x < 19 := qBound x 0; omega
  have h := extract (extract middle_all f) (qBound x 1)
  simp only [Nat.sub_add_cancel u,beq_iff_eq] at h
  rw [←h]
  exact covers (stop:=start) (gap:=0) (by intros; simp [start,bits,Nat.testBit_zero]) hx 4

/-- Row a stores the nine-bit words for the outer sum a. -/
def mask : Nat → Nat
  | 1 => 0x31bfe10a00000
  | 2 => 0xe000011fc0100440000000000
  | 3 => 0x14f4e000000000000000000
  | 4 => 0x5c000000000000000000030000103000000000000000000000
  | 5 => 0x1035fa000000000000000000000000000000000
  | 6 => 0x1000010fc000000000000000000000000000000000000
  | 7 => 0x10fe0000000000000000000000000000000000000000
  | 8 => 0xf000000000000000000000000000000000000000000
  | 9 => 0x17a0000000000000000000000000000000000000000e00000000010000000000000000000000000000000000000000000000
  | 10 => 0x11f4c000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x3000e10a000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x13b0000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x20000000001004400000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x11fc00000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x1004e0000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 16 => 0x4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0x7c0000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

/-- Five bits per index, zero for an impossible word. -/
def decode (w : Nat) : Nat :=
  ((bigHex% "4a52948000000000000000000000000000000000000000000000000000000000000000000902529481200000000000000000000000240000000000000000001a0000000000f042318420003c0e7bdee739ce73800000000000d000000016b0340c0358c6018c5ad600000b0000a5816a5294a02800528000000000000000000000000000000000000000000000004a520000000000000000000000000000000010042100000000000090000000006000074210839ce739ce00000600005318c6318a501405294a5280a0000000000000000000000008400000000000000010840000040000300c8418c6300c0218c62108421080000000000020000000021008010882108421084200000100000080200000000000000000000000000") >>> (5*w)) % 32

def safe (a b : Nat) : Bool :=
  let z := possible mid 4 5 a b
  z &&& mask a == z

theorem safe_all : each 18 (fun i => each 19 (safe (i+1))) = true := by decide +kernel

def reads (a w : Nat) : Bool := !(mask a).testBit w || decode w == a

theorem reads_all : each 18 (fun i => each 512 (reads (i+1))) = true := by decide +kernel

theorem read (hx : 0<x) : decode (bits x 9) = A x := by
  have a := qBound x 0
  have b := qBound x 1
  have u := sumPos hx
  have f : A x - 1 < 18 := by change A x < 19 at a; omega
  have h := extract (extract safe_all f) b
  have r := extract (extract reads_all f) (show bits x 9 < 512 from bounded x _)
  simp only [safe,reads,Nat.sub_add_cancel u,beq_iff_eq] at h r
  have z := congrArg (fun t : Nat => t.testBit (bits x 9)) h
  change (_ &&& _ : Nat).testBit _ = _ at z
  rw [Nat.testBit_and,covers middle hx,Bool.true_and] at z
  simpa [z] using r

theorem growth_sum (hx : 0<x) (hy : 0<y) (h : Same G x y 9) : A x = A y := by
  rw [←read hx,←read hy,bits_eq h]

end DecimalRead
