import SampleTrace

/-! A marker inside a common prefix of opposite sums determines the
next width bit for all completions. A prefix of pairs can therefore
be read adaptively without looking ahead at the next unused pair. -/
namespace DecimalSample
open Middle (width upper next high)
open Ordinary (orbit)

def rows (a : Nat) : Strip := fun t => real (orbit 10 a t)
def bits (a : Nat) : Tape := fun t => upper ten (orbit 10 a t) 0

variable {x y : Row} {n i r e a b t : Nat}

theorem low_prefix (v : Valid x n) (u : Valid y n)
    (p : Agree x y 0 r) (zero : x.c 0 = y.c 0)
    (fit : r < n) (d : i ≤ r) :
    x.c (i+1) = y.c (i+1) ∧ x.d i = y.d i := by
  have step (i : Nat) (d : i ≤ r) (same : x.c i = y.c i) :
      x.c (i+1) = y.c (i+1) ∧ x.d i = y.d i := by
    have := v.low i (by omega)
    have := u.low i (by omega)
    have := v.smallL i (by omega)
    have := u.smallL i (by omega)
    have := p i (by omega) d
    omega
  induction i with
  | zero => exact step 0 d zero
  | succ i ih => exact step (i+1) d (ih (by omega)).1

theorem outer_match (f : n ≤ width ten a) (h : n ≤ width ten b)
    (fit : r < n) (p : Agree (real a) (real b) 0 r)
    (endpt : (real a).q r ≠ 9) :
    upper ten a 0 = upper ten b 0 ∧
    ∀ i, i < r+upper ten a 0 →
      (real (next 10 a)).q i = (real (next 10 b)).q i := by
  have v := literal a n f
  have u := literal b n h
  have matchH := fun j h => high_match v.toValid u.toValid p fit endpt
    (Nat.zero_le j) h
  have same : upper ten a 0 = upper ten b 0 := (matchH 0 (by omega)).1
  refine ⟨same,?_⟩
  intro i d
  have := v.bit
  have lo := (low_prefix v.toValid u.toValid p rfl fit (i:=i) (by omega)).2
  by_cases s : upper ten a 0 ≤ i
  · have hi := (matchH (i-upper ten a 0) (by omega)).2 (by omega)
    have ta := v.join (i-upper ten a 0) (by omega)
    have tb := u.join (i-upper ten a 0) (by omega)
    rw [←same,Nat.sub_add_cancel s] at tb
    rw [Nat.sub_add_cancel s] at ta
    rw [ta,tb,lo,hi]
  · have g : upper ten a 0 = 1 := by omega
    have ga := (Middle.grows ten a (Middle.positive ten (by omega))).2 g
    have gb := (Middle.grows ten b (Middle.positive ten (by omega))).2 (by omega)
    have eq : i = 0 := by omega
    rw [eq] at lo ⊢
    change (real a).d 0+high ten (next 10 a) 0 = (real b).d 0+high ten (next 10 b) 0
    rw [lo,ga,gb]

theorem fits_later (p : n ≤ width ten a) (t : Nat) :
    n ≤ width ten (orbit 10 a t) := by
  induction t with
  | zero => exact p
  | succ t ih => exact Nat.le_trans ih (Middle.length_step ten (orbit 10 a t)).1

theorem genuine (p : n ≤ width ten a) (t : Nat) : Runs (rows a) n (bits a) t :=
  fun i _ => literal _ _ (fits_later p i)

variable {l z g : Tape} {s : Strip}

/-- The right wall alone controls the external end. -/
theorem Gate.predict (A : Gate (rows a) n (bits a) t l z)
    (f : n ≤ width ten a) (h : n ≤ width ten b)
    (p : Agree (real a) (real b) 0 (z 0)) (d : i ≤ t) :
    Agree (rows a i) (rows b i) 0 (z i) ∧ bits a i = bits b i := by
  induction i with
  | zero =>
    exact ⟨p,(outer_match f h (A.bounded 0 d) p (A.keepR 0 d)).1⟩
  | succ i ih =>
    have le : i ≤ t := by omega
    have k := (outer_match (fits_later f i) (fits_later h i) (A.bounded i le)
      (ih le).1 (A.keepR i le)).2
    have same : Agree (rows a (i+1)) (rows b (i+1)) 0 (z (i+1)) := by
      intro j _ bound
      have r := (A.shrink i d).hi
      exact k j (Nat.lt_of_le_of_lt bound r)
    exact ⟨same,(outer_match (fits_later f _) (fits_later h _)
      (A.bounded _ d) same (A.keepR _ d)).1⟩

/-- Two separated intervals determine the whole strip between their
chosen endpoints. -/
theorem Gate.span {a b : Tape} (A : Gate s n g t l a) (B : Gate s n g t b z)
    (v : Runs s n g t) (sep : a 0 < b 0) : Gate s n g t l z := by
  have le (j : Nat) (d : j ≤ t) : l j ≤ z j := by
    have := A.order _ d
    have := B.order _ d
    have := (A.nested v d).2
    have := (B.nested v d).1
    omega
  refine ⟨B.bounded,le,A.keepL,B.keepR,?_⟩
  intro j d
  exact ⟨(A.shrink j d).lo,(B.shrink j d).hi,le _ d⟩

end DecimalSample
