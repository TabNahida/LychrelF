import Init

/-!
Finite cores in the neutral twelve-step decimal calculation.
Use units first. The mirror sums run through the centre and back out.
-/
namespace DecimalRate

def sums (x : List Nat) := List.zipWith Nat.add x x.reverse

def value : List Nat → Nat
  | [] => 0
  | a::t => a + 10 * value t

def digits : List Nat → Nat → List Nat
  | [],_ => []
  | a::t,c => (a+c)%10 :: digits t ((a+c)/10)

def carry : List Nat → Nat → Nat
  | [],c => c
  | a::t,c => carry t ((a+c)/10)

def image (e : Nat) (x : List Nat) := digits (sums x) 0 ++ List.replicate e 0

theorem symmetric (x : List Nat) : (sums x).reverse = sums x := by
  unfold sums
  rw [List.reverse_zipWith (by simp), List.reverse_reverse, List.zipWith_comm]
  have h : (fun b a => Nat.add a b) = Nat.add := by
    funext b a
    exact Nat.add_comm a b
  rw [h]

theorem zip_value {x y : List Nat} (eq : x.length = y.length) :
    value (List.zipWith Nat.add x y) = value x + value y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [value]
  | cons a x ih =>
    cases y with
    | nil => simp at eq
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at eq
      rw [List.zipWith_cons_cons, value, value, value, ih eq]
      change (a + b) + _ = _
      omega

theorem column_value (q : List Nat) (c : Nat) :
    value (digits q c) + 10^q.length * carry q c = value q + c := by
  induction q generalizing c with
  | nil => simp [digits, value, carry]
  | cons a q ih =>
    rw [digits, value, carry, value, List.length_cons, Nat.pow_succ,
        Nat.mul_comm (10^q.length) 10, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
    have step := ih ((a+c)/10)
    omega

theorem value_zeros (q : List Nat) (e : Nat) :
    value (q ++ List.replicate e 0) = value q := by
  induction q with
  | nil => induction e <;> simp_all [List.replicate_succ, value]
  | cons a q ih => simp [value, ih]

theorem normalized (e : Nat) (x : List Nat) (overflow : carry (sums x) 0 = 1) :
    value (image e x) + 10^x.length = value x + value x.reverse := by
  rw [image, value_zeros]
  have h := column_value (sums x) 0
  rw [overflow, Nat.mul_one, Nat.add_zero] at h
  simp only [sums, List.length_zipWith, List.length_reverse, Nat.min_self] at h
  exact h.trans (zip_value (by simp))

theorem digits_length (q : List Nat) (c : Nat) : (digits q c).length = q.length := by
  induction q generalizing c <;> simp_all [digits]

theorem small_carry {q : List Nat} {c : Nat}
    (h : ∀ a ∈ q, a ≤ 18) (hc : c ≤ 1) : carry q c ≤ 1 := by
  induction q generalizing c with
  | nil => exact hc
  | cons a q ih =>
    simp only [List.forall_mem_cons] at h
    exact ih h.2 (by omega)

theorem digits_append (x y : List Nat) (c : Nat) :
    digits (x ++ y) c = digits x c ++ digits y (carry x c) := by
  induction x generalizing c <;> simp_all [digits, carry]

theorem high_nines (k : Nat) :
    digits (List.replicate k 9) 0 = List.replicate k 9 ∧ carry (List.replicate k 9) 0 = 0 := by
  induction k <;> simp_all [List.replicate_succ, digits, carry]

theorem low_nines (k : Nat) :
    digits (List.replicate k 9) 1 = List.replicate k 0 := by
  induction k <;> simp_all [List.replicate_succ, digits]

/-- Project a prefix of mirror sums, with a possible carry at the high end. -/
def project (e : Nat) (q : List Nat) (c : Nat) :=
  List.zipWith Nat.add (digits q 0) (List.replicate e 0 ++ (digits q.reverse c).reverse)

theorem padding (e k : Nat) (x : List Nat) (overflow : carry (sums x) 0 = 1) :
    project e (sums x ++ List.replicate (e+k) 9) 0 =
      sums (image e x) ++ List.replicate k 9 := by
  unfold project
  rw [digits_append, overflow, low_nines, List.reverse_append, List.reverse_replicate,
      symmetric, digits_append, (high_nines _).1, (high_nines _).2, List.reverse_append,
      List.reverse_replicate, ← List.replicate_append_replicate (n:=e) (m:=k) (a:=0),
      ← List.append_assoc, ← List.append_assoc, List.zipWith_append (by simp [Nat.add_comm])]
  simp [sums, image, List.zipWith_replicate]

theorem projection (e : Nat) (q tail : List Nat) (small : ∀ a ∈ tail, a ≤ 18) :
    ∃ c ≤ 1, (project e (q ++ tail) 0).take q.length = project e q c := by
  refine ⟨carry tail.reverse 0, small_carry (by simpa using small) (by decide), ?_⟩
  unfold project
  rw [List.take_zipWith, digits_append, List.reverse_append, digits_append,
      List.reverse_append, ← List.append_assoc, List.take_append_of_le_length
        (by simp [digits_length]), List.take_append_of_le_length (by simp [digits_length])]
  conv => rhs; rw [List.zipWith_eq_zipWith_take_min]
  simp only [List.length_append, List.length_reverse, List.length_replicate, digits_length,
    Nat.min_eq_left (Nat.le_add_left _ _)]

def orient (flip : Bool) (q : List Nat) :=
  if flip then q.map (fun s => 18-s) else q

theorem orient_padding (flip : Bool) (q : List Nat) (n : Nat) :
    orient flip (q ++ List.replicate n 9) =
      orient flip q ++ List.replicate n 9 := by
  cases flip <;> simp [orient]

/-- A cut after r leading nines also removes r nines at the far end.
Dropping only the leading ones absorbs the other ones into the tail. -/
theorem peel (e k r : Nat) (x y : List Nat) (flip : Bool)
    (overflow : carry (sums x) 0 = 1)
    (cut : orient flip (sums (image e x)) =
      List.replicate r 9 ++ y ++ List.replicate r 9) :
    (orient flip (project e (sums x ++ List.replicate (e+k) 9) 0)).drop r =
      y ++ List.replicate (r+k) 9 := by
  rw [padding e k x overflow, orient_padding, cut]
  rw [List.append_assoc, List.append_assoc,
      List.replicate_append_replicate]
  simp

/-- The number of completed rounds, growth steps and peeled pairs are
accumulated separately. A graph edge may underestimate the true peel. -/
inductive Walk {α : Type} (v : α → Int) :
    α → Int → α → Int → Int → Int → Int → Prop
  | stop {x m} : Walk v x m x m 0 0 0
  | step {x y z : α} {m n u a g r A G P l : Int}
      (width : n + 2*r = m + g)
      (loss : l ≤ r)
      (score : v x + 167*a - 83*l ≤ v y)
      (next : Walk v y n z u A G P) :
      Walk v x m z u (a+A) (g+G) (r+P)

theorem accumulate {α : Type} {v : α → Int} {x y : α} {m n a g r : Int}
    (path : Walk v x m y n a g r) :
    n + 2*r = m+g ∧ v x + 167*a - 83*r ≤ v y := by
  induction path with
  | stop => simp
  | step width loss score next ih => omega

theorem screened {F W m V : Int}
    (minimum : 19 ≤ m) (old : W ≤ 12*(m-19)) (future : 48 ≤ 12*m+V)
    (possible : 83*(m-19) ≤ 2*F) :
    m = 19 ∨ (20 ≤ m ∧ W ≤ 12*(m-19) ∧ 83*(m-19) ≤ 2*F ∧ 48-12*m ≤ V) := by
  omega

/-- A possible violation has to admit the last twelve steps with this
budget. In the finite test all such predecessor trees are empty. -/
theorem strict {α : Type} {v : α → Int} {x y z : α}
    {R r k h m P p cap : Int} (width : k ≤ r) (start : 0 ≤ v x)
    (before : Walk v x k z h (R-5) (3*(R-5)) P)
    (last : Walk v z h y m 1 3 p)
    (bound : v z ≤ cap)
    (excluded : 83*(m-19) ≤ 2*v y →
      83*(m-19) ≤ 2*(cap+167-83*p) → False) :
    85*(R-4) < 83*(r-19) := by
  have a := accumulate before
  have b := accumulate last
  by_cases ok : 85*(R-4) < 83*(r-19)
  · exact ok
  · exact False.elim (excluded (by omega) (by omega))

theorem integer_rate {R r : Int} (h : 85*(R-4) < 83*(r-19)) :
    R+16+(2*(R-4))/83 ≤ r := by omega

theorem equality {R r : Int} (h : 4 ≤ R)
    (base : R = 4 → 19 ≤ r)
    (step : 4 < R → 85*(R-4) < 83*(r-19)) :
    85*(R-4) ≤ 83*(r-19) ∧
    (85*(R-4) = 83*(r-19) ↔ R = 4 ∧ r = 19) := by
  by_cases a : R = 4
  · have := base a
    omega
  · have := step (by omega)
    omega

/-- For R at least ten the other exterior's sharp peak bound also implies
the strict rate. The gap at the least depth at time zero is at most M. -/
theorem both_types {R M r : Int} (large : 10 ≤ R) (size : r ≤ M)
    (cases : 85*(R-4) < 83*(r-19) ∨ 15*R+1 ≤ 6*M) :
    R+16+(2*(R-4))/83 ≤ M := by
  apply integer_rate
  omega

#print axioms normalized
#print axioms padding
#print axioms projection
#print axioms peel
#print axioms accumulate
#print axioms screened
#print axioms strict
#print axioms integer_rate
#print axioms equality
#print axioms both_types
end DecimalRate
