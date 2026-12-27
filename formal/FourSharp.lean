import FourDigits

/-!
Five tight gaps exist in the exact four-pair graph. All four
initial blocks have short affine prefixes and constant-length tails.
The first block already closes on the three outer pairs.
-/
namespace FourPair.Sharp
open EndpointGrowth DyadicGap
set_option maxHeartbeats 3600000
variable {b r t p : Nat}

def pt (s q u v : Nat) : Rim := ⟨⟨s,q⟩,u,v⟩
def a (b p : Nat) := pt (2*p-1) (b-1) (2*b-10*p) (24*p-2)
def c (b p : Nat) := pt (2*p-1) (b-1) (2*b-10*p) (b-1)
def d (b p : Nat) := pt (2*p-1) (b-1) (2*b-8*p) (b-1)
def e (b p : Nat) := pt (4*p-1) (b-1) (2*b-(17*p+1)) (2*b-(10*p+2))
def mid (b : Nat) := pt 1 (b-1) (2*b-9) (b-7)
def tail (b p : Nat) := pt 1 (b-1) (112*p-20) (80*p-27)

macro "columns" : tactic =>
  `(tactic| (simp [a,c,d,e,mid,tail,pt,Valid,Flat,Quiet,Rise,Jump,Cell,Gate,Out] <;> omega))

theorem grow {op : Nat → Nat → Rim}
    (valid : 61≤b → Valid b (op b 1))
    (step : ∀ p, 1≤p → 128*p≤b+3 → Stable b (op b p) (op b (2*p)))
    (big : 64*2^t≤b+3) : Strip b (op b 1) (op b (2^t)) t := by
  induction t with
  | zero => exact .empty (valid (by omega))
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^t)] at big ⊢
    exact (ih (by omega)).snoc (step _ (Nat.two_pow_pos _) (by omega))

theorem growA (big : 64*2^t≤b+3) : Strip b (a b 1) (a b (2^t)) t := by
  refine grow ?_ ?_ big
  · intro; columns
  · intro p pos ok
    refine .make 1 1 0 0 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns

theorem growC (big : 64*2^t≤b+3) : Strip b (c b 1) (c b (2^t)) t := by
  refine grow ?_ ?_ big
  · intro; columns
  · intro p pos ok
    refine .make 1 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns

theorem growD (big : 64*2^t≤b+3) : Strip b (d b 1) (d b (2^t)) t := by
  refine grow ?_ ?_ big
  · intro; columns
  · intro p pos ok
    refine .make 1 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns

theorem growE (big : 64*2^t≤b+3) : Strip b (mid b) (e b (2^t)) (t+1) := by
  induction t with
  | zero =>
    have first : Stable b (mid b) (e b 1) := by
      refine .make 1 1 0 0 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns
    exact (Strip.empty (X:=mid b) (b:=b) (by columns)).snoc first
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^t)] at big ⊢
    have := Nat.two_pow_pos t
    apply (ih (by omega)).snoc
    refine .make 1 1 0 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns

/-- Finish with the incoming carries 001101. -/
theorem gap1 (pow : p=2^t) (band : b+3=64*p) :
    Block b (a b 1) (c b 1) (t+5) := by
  have pos : 1≤p := by rw [pow];exact Nat.two_pow_pos _
  have s := growA (b:=b) (t:=t) (by omega)
  rw [←pow] at s
  have s := s.snoc (Z:=pt (4*p-1) (64*p-4) (108*p-6) (48*p-3))
    (by refine .make 1 1 0 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (8*p-1) (64*p-4) (88*p-6) (96*p-5))
    (by refine .make 1 1 0 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (16*p-1) (64*p-4) (48*p-5) (64*p-2))
    (by refine .make 1 1 0 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (32*p-2) (128*p-8) (96*p-9) 3)
    (by refine .make 0 0 0 1 0 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (64*p-3) (128*p-9) (64*p-11) 7)
    (by refine .make 1 1 1 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  refine ⟨_,s,.make 1 0 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> columns

/-- Finish with the incoming carries 010001. -/
theorem gap2 (pow : p=2^t) (band : b+3=64*p) :
    Block b (c b 1) (d b 1) (t+5) := by
  have pos : 1≤p := by rw [pow];exact Nat.two_pow_pos _
  have s := growC (b:=b) (t:=t) (by omega)
  rw [←pow] at s
  have s := s.snoc (Z:=pt (4*p-1) (64*p-4) (108*p-6) (64*p-4))
    (by refine .make 1 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (8*p-1) (64*p-4) (88*p-5) 0)
    (by refine .make 1 1 0 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (16*p-1) (64*p-4) (48*p-4) 1)
    (by refine .make 1 1 0 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (32*p-2) (128*p-8) (96*p-8) 2)
    (by refine .make 0 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (64*p-3) (128*p-9) (64*p-9) 5)
    (by refine .make 1 1 1 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  refine ⟨_,s,.make 1 0 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> columns

/-- Finish with the incoming carries 000111. -/
theorem gap3 (pow : p=2^t) (band : b+3=64*p) :
    Block b (d b 1) (mid b) (t+5) := by
  have pos : 1≤p := by rw [pow];exact Nat.two_pow_pos _
  have s := growD (b:=b) (t:=t) (by omega)
  rw [←pow] at s
  have s := s.snoc (Z:=pt (4*p-1) (64*p-4) (112*p-6) (64*p-4))
    (by refine .make 1 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (8*p-1) (64*p-4) (96*p-6) (64*p-4))
    (by refine .make 1 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (16*p-1) (64*p-4) (64*p-6) (64*p-4))
    (by refine .make 1 1 0 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (32*p-2) (128*p-8) (128*p-11) (64*p-4))
    (by refine .make 0 0 0 1 0 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (64*p-3) (128*p-9) (128*p-14) 0)
    (by refine .make 1 1 1 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  refine ⟨_,s,.make 1 1 1 0 1 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> columns

/-- Finish with the incoming carries 11111. -/
theorem gap4 (pow : p=2^t) (band : b+3=64*p) :
    Block b (mid b) (tail b p) (t+5) := by
  have pos : 1≤p := by rw [pow];exact Nat.two_pow_pos _
  have s := growE (b:=b) (t:=t) (by omega)
  rw [←pow] at s
  have s := s.snoc (Z:=pt (8*p-1) (64*p-4) (94*p-7) (108*p-8))
    (by refine .make 1 1 0 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (16*p-1) (64*p-4) (60*p-7) (88*p-8))
    (by refine .make 1 1 0 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (32*p-2) (128*p-8) (120*p-13) (48*p-9))
    (by refine .make 0 0 0 1 0 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  have s := s.snoc (Z:=pt (64*p-3) (128*p-9) (112*p-19) (96*p-16))
    (by refine .make 1 1 1 0 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> columns)
  refine ⟨_,s,.make 1 1 1 1 1 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> columns
