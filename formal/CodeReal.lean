import CodeBound

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

def schedule (x : Nat) : Modes → Nat → Prop
  | [],_ => True
  | d::w,t => factor (O x t)=d ∧ schedule x w (t+1)

def repeats (x : Nat) := ∀ r, schedule x cycle (53*r)
def active (x j : Nat) :=
  ∀ t, DecimalSignal.At (O x t) j ∧ pair ten (O x t) j≠9

def sums (x j t : Nat) := pair ten (O x t) j
def reads (x j t : Nat) := (cut (O x t) j).c
def gates (x j t : Nat) := cut (O x t) (j+1)

theorem from_int (p : 0<x) (u : j<W x) (a : active x j)
    {v : Modes} (k : schedule x v i) :
    Rows (sums x j) (reads x j) (gates x j) v i := by
  induction v generalizing i with
  | nil => trivial
  | cons d w ih =>
    rw [Rows]
    rw [schedule] at k
    refine ⟨?_,ih k.2⟩
    obtain ⟨⟨b,r,e⟩,n⟩ := a i
    have v : reads x j i=b := by simp [reads,e,neutral]
    rw [v,←k.1]
    exact follows (Nat.lt_of_lt_of_le u (DecimalStrip.room p i)) r e n

theorem real_trail (p : 0<x) (u : j<W x) (a : active x j) (k : repeats x) :
    Trail (sums x j) (reads x j) (gates x j) := fun r => from_int p u a (k r)

/-- For actual decimal orbits, bounded integral gluing of the two
    readings is equivalent to agreement of all the high bits on flats. -/
theorem reading_test (p : 0<x) (u : j<W x) (a : active x j) (r : repeats x)
    (v : 0<y) (w : k<W y) (b : active y k) (z : repeats y) :
    Congruent (reads x j) (reads y k) ↔
      ∀ n, EqualBits (gates x j) (gates y k) cycle (53*n) :=
  integral_test (real_trail p u a r) (real_trail v w b z)

end DecimalCoding
