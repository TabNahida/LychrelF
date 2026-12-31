import ShortBranch

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalDelay (seen)

/-- The prefix tree starts after the outer sum, which is already
known from the first nine bits. The low 2048 values name a leaf.
Otherwise a node points to a list of 19 children, one per new sum. -/
def covers (d w t n tree : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | k+1, i, q =>
    let j := (tree >>> (12*i)) % 4096
    if j<2048 then
      let r := row d w j
      decide (j<n) && r.q==q && r.f==3 && r.n==t
    else
      each 19 fun c => covers d w t n tree k (1+19*(j-2048)+c) (q++[c])

theorem complete {tree : Nat} {q : List Nat} (h : each n (audit d w)=true)
    (test : covers d w t n tree k i q=true)
    (hx : 0<x) (s : seen x q.length=q) (f : bits x t=w) : False := by
  induction k generalizing i q with
  | zero => simp [covers] at test
  | succ k ih =>
    rw [covers] at test
    dsimp only at test
    split at test
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
      obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := test
      apply certified h a _ hx (by rw [b,s]) (Or.inl c)
      change bits x (row d w _).n = w%2^(row d w _).n
      rw [e,f]
      exact (Nat.mod_eq_of_lt (show w<2^t by rw [←f]; exact bounded x _)).symm
    · have u := extract test (qBound x q.length)
      apply ih u
      rw [List.length_append,List.length_singleton,seen,DecimalDelay.extend,Nat.zero_add]
      unfold seen at s
      rw [s]

def banned (t w : Nat) := ∀ x, 0<x → bits x t ≠ w

theorem ban {tree : Nat} (h : each n (audit d w)=true) (t9 : 9≤t)
    (test : covers d w t n tree 5 0 [decode (w/2^(t-9))]=true) : banned t w := by
  intro x hx f
  apply complete h test hx _ f
  rw [←f,Pulse.firstBits x t9,read hx]
  rfl

end DecimalRead.ShortPeriod
