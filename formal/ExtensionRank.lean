import ExtensionPivot

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

variable {U : Grid} {R : Type} {op : R → R → R} {base : R} {f g : Nat → R}

/-- Apply the rectangular matrix of low carries to a column of
coefficients. The only coefficients in the matrix are zero and one.
The fold also works over an arbitrary left-cancellative operation. -/
def combine (U : Grid) (w : Nat) (op : R → R → R) (base : R)
    (f : Nat → R) (t : Nat) : Nat → R
  | 0 => base
  | k+1 =>
    let v := combine U w op base f t k
    if (U t (w+k)).c=1 then op v (f k) else v

theorem equal_prefix (l : ∀ j, j<k → f j=g j) :
    combine U a op base f t k=combine U a op base g t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [combine,combine,ih (fun j h => l j (by omega)),l _ (by omega)]

theorem at_pivot (p : 0<x) (h : Board x n U) (l : i<k) (b : k≤21*n) :
    combine U (W x) op base f (event i) k=
      op (combine U (W x) op base f (event i) i) (f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=i
    · subst k
      rw [combine,(pivot p h (by omega : i<21*n)).1]
      rfl
    have a : i<k := by omega
    have t := (pivot p h b).2 (event i) (event_later a)
    rw [combine,t]
    exact ih a (by omega)

/-- The 21n by 21n submatrix at the gain times is unit lower
triangular. In particular this gives full column rank over any field. -/
theorem independent (p : 0<x) (h : Board x n U)
    (cancel : ∀ z a b, op z a=op z b → a=b)
    (e : ∀ t, t<53*n → combine U (W x) op base f t (21*n)=combine U (W x) op base g t (21*n)) :
    ∀ k, k<21*n → f k=g k := by
  intro k l
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have r := e (event k) (event_bound l)
    have z := at_pivot (op:=op) (base:=base) (f:=f) p h l (Nat.le_refl _)
    have y := at_pivot (op:=op) (base:=base) (f:=g) p h l (Nat.le_refl _)
    have t : ∀ i, i<k → f i=g i := fun i u => ih i u (by omega)
    rw [z,y,equal_prefix t] at r
    exact cancel _ _ _ r

abbrev Bit := Fin 2

def xorBit (a b : Bit) : Bit := ⟨(a.val+b.val)%2,by omega⟩

def encode (U : Grid) (w n : Nat) (f : Nat → Bit) (r i : Nat) :=
  (combine U w xorBit 0 f (53*r+i) (21*n)).val

open DecimalSignal (Tape Matches)

theorem binary (U : Grid) (w n : Nat) (v : Nat → Bit) (r : Nat) :
    Tape 1 (encode U w n v r) := by
  intro i _
  exact Nat.le_of_lt_succ (Fin.isLt _)

variable {l₁ l₂ : Nat → Bit}

theorem decode (p : 0<x) (h : Board x n U) :
    (∀ r, r<n → Matches 1 (encode U (W x) n l₁ r) (encode U (W x) n l₂ r)) ↔
    ∀ i, i<21*n → l₁ i=l₂ i := by
  constructor
  · intro z
    apply independent (base:=0) (op:=xorBit) p h
    · decide +kernel
    intro t k
    have d := z (t/53) (by omega) (t%53) (by omega)
    rw [encode,encode,show 53*(t/53)+t%53=t by omega] at d
    exact Fin.ext d
  intro z r _ i _
  rw [encode,encode,equal_prefix z]

end DecimalExtension
