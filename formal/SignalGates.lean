import SignalBlock
import StripStep

namespace DecimalSignal
open DecimalStrip (Gate Cell)
set_option maxHeartbeats 800000
variable {d s t q r h l i j k n m x : Nat} {u v f : Nat → Nat}

/-- Gate.a stores the signed high offset plus one. -/
def neutral (d s : Nat) : Gate := ⟨d*s,s⟩

def Joined (d s t q r : Nat) :=
  (d=1 ∨ d=10) ∧ s≤1 ∧ t≤1 ∧
    ∃ h l, Cell d (neutral d s) (neutral d t) q h l ∧ r=h+l

theorem rigid (j : Joined d s t q r) (z : d=10 ∨ q=9 ∨ r=9) :
    q=9 ∧ r=9 ∧ s=t := by
  obtain ⟨mode,a,b,h,l,⟨m,p,g,e,f⟩,l'⟩ := j
  rcases mode with rfl|rfl <;> simp only [neutral,Nat.one_mul] at e f <;> omega

theorem equal_legal (m : d=1 ∨ d=10) (b : s≤1) : Joined d s s 9 9 := by
  refine ⟨m,b,b,9*s,9-9*s,?_⟩
  rcases m with rfl|rfl <;> simp only [Cell,neutral,Nat.one_mul] <;> omega

theorem rise {x' : Nat → Nat} (w : 0<n) (a : ∀ j, j<n → Joined (f j) (u j) (v j) (x' j) (x' (j+1)))
    (b : f 0=10) (p : i≤n) : x' i=9 := by
  cases n with
  | zero => omega
  | succ n =>
    induction i with
    | zero => exact (rigid (a 0 (by omega)) (.inl b)).1
    | succ i ih => exact (rigid (a i p) (.inr (.inl (ih (by omega))))).2.1

def mode (n i : Nat) : Nat := ((rounds n)[i]?.getD 1).toNat

theorem alphabet (p : i<53*n) : mode n i=1 ∨ mode n i=10 := by
  have b : i<(rounds n).length := by rw [len]; exact p
  have m := (safe n).modes _ (List.getElem_mem b)
  unfold mode
  rw [List.getElem?_eq_getElem b]
  rcases m with z|z <;> rw [z] <;> decide

theorem begins (p : 0<n) : mode n 0=10 := by
  cases n with
  | zero => omega
  | succ n => rfl

def Tape (n : Nat) (u : Nat → Nat) := ∀ i, i<53*n → u i≤1

def Matches (n : Nat) (u v : Nat → Nat) := ∀ i, i<53*n → u i=v i

def Stripe (n : Nat) (u v q : Nat → Nat) :=
  ∀ i, i<53*n → Joined (mode n i) (u i) (v i) (q i) (q (i+1))

theorem identical (p : 0<n) (c : Stripe n u v f) :
    Matches n u v ∧ ∀ j, j≤53*n → f j=9 := by
  have r (j : Nat) (h : j≤53*n) := rise (by omega) c (begins p) h
  exact ⟨fun j h => (rigid (c j h) (.inr (.inl (r j (by omega))))).2.2,r⟩

theorem realize (a : Tape n u) (e : Matches n u v) : Stripe n u v (fun _ => 9) := by
  intro i h; rw [←e i h]
  exact equal_legal (alphabet h) (a i h)

def diff (u v : Nat → Nat) (i : Nat) : Int := (u i : Int) - v i

theorem zero_score {w : List Int} {z : Nat → Int} (e : Silent w z) : score w z=0 := by
  induction w generalizing z with
  | nil => rfl
  | cons d w ih =>
    have a : z 0=0 := e 0 (by simp)
    have b : Silent w (rest z) := by
      intro i h; exact e (i+1) (by simpa using h)
    rw [score,a,ih b]; simp

def Test (n : Nat) (u v : Nat → Nat) := N n ∣ score (rounds n) (diff u v)

theorem exact_test (p : 0<n) (a : Tape n u) (b : Tape n v) :
    Test n u v ↔ Matches n u v := by
  constructor
  · intro l
    have sm : Small (rounds n) (diff u v) := by
      intro i h; rw [len] at h
      have := a i h; have := b i h
      unfold diff; omega
    intro i h
    have := criterion p sm l i (by rw [len]; exact h)
    unfold diff at this; omega
  · intro e
    have y : Silent (rounds n) (diff u v) := by
      intro i h; rw [len] at h
      simp [diff,e i h]
    rw [Test,zero_score y]; simp

/-- The odd projection is exact for these gates even with both end sums free. -/
theorem join_iff (p : 0<n) (a : Tape n u) (b : Tape n v) :
    Test n u v ↔ ∃ q, Stripe n u v q :=
  (exact_test p a b).trans ⟨fun e => ⟨_,realize a e⟩,
    fun ⟨_,s⟩ => (identical p s).1⟩

end DecimalSignal
