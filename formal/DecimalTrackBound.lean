import DecimalTrackExamples

/-! A finite certificate of implications between layers, and the
resulting estimates. The concrete graph checks are external to Lean. -/
namespace DecimalTracking

def index (i : Nat) := if i < 22 then i else 22 + (i-22)%4

-- One group per layer, with two extra groups when both ends are trimmed.
def price (i : Nat) := i + 2*((i-7)/4)
def cost (i : Nat) := if 10 ≤ i ∧ i%4 = 2 then 3 else 1

theorem cycle (i : Nat) :
    index i < 26 ∧ price (i+1) = price i + cost (index i) ∧
    (index (i+1) = index i+1 ∨ (index i+1 = 26 ∧ index (i+1) = 22)) := by
  unfold index price cost
  split <;> split <;> split <;> omega

-- Accept i h n means that layer i admits n complete groups with h
-- more pairs to remove. Empty paths are allowed after paying a loss.
structure Certificate where
  Accept : Nat → Nat → Nat → Prop
  terminal : ∀ i, i < 26 → ∀ n, Accept i 0 n → n ≤ 3
  project : ∀ i, i < 26 → ∀ h n, Accept i (h+1) n →
    ∃ m, Accept (i+1) h m ∧ n ≤ m + cost i
  repeatLayer : ∀ h n, Accept 26 h n → Accept 22 h n

namespace Certificate
variable (C : Certificate)

theorem bound {i h n : Nat} (path : C.Accept (index i) h n) :
    n + price i ≤ 3 + price (i+h) := by
  induction h generalizing i n with
  | zero =>
    rw [Nat.add_zero]
    have := C.terminal (index i) (cycle i).1 n path
    omega
  | succ h ih =>
    obtain ⟨small,paid,change⟩ := cycle i
    obtain ⟨m,next,loss⟩ := C.project _ small _ _ path
    have w : C.Accept (index (i+1)) h m := by
      rcases change with eq | ⟨a,b⟩
      · rw [eq]; exact next
      · rw [a] at next
        rw [b]
        exact C.repeatLayer _ _ next
    have t := ih w
    rw [show i+1+h=i+(h+1) by omega] at t
    omega

theorem start {n h : Nat} (path : C.Accept 0 h n) :
    n ≤ 3+h+2*((h-7)/4) := by
  have t := C.bound (i:=0) path
  simp only [price,Nat.zero_add] at t
  omega

end Certificate

def skip (m : Nat) := (m-33)/3

theorem room {w m j b : Nat} (wide : 142 ≤ w) (oddCap : b ≤ m+1)
    (after : skip m ≤ j) : b+106 ≤ w+3*j := by
  unfold skip at after
  omega

theorem largeGap {m R n j : Nat} (C : Certificate) (large : 16 ≤ m)
    (early : j ≤ skip m) (interval : 12*(R-j) ≤ 8*n+14)
    (path : C.Accept 0 (m/2+2) n) :
    R ≤ j + m/2 + 2 ∧ R+7 ≤ m := by
  have := C.start path
  unfold skip at early
  omega

theorem smallGap {m R : Nat} (small : m ≤ 15) (three : 3 ≤ R)
    (a : m ≤ 9 → R < 3) (b : m ≤ 11 → R < 4)
    (c : m ≤ 13 → R < 6) (d : m ≤ 15 → R < 8) :
    R+7 ≤ m := by omega

theorem neutralGap {m r R : Nat} (three : 3 ≤ R) (room : r ≤ m)
    (bound : 12*R+73 ≤ 12*max r 9) : R+7 ≤ m := by omega

#print axioms cycle
#print axioms Certificate.bound
#print axioms Certificate.start
#print axioms room
#print axioms largeGap
#print axioms smallGap
#print axioms neutralGap
end DecimalTracking
