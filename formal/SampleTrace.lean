import SampleWalls

/-! A certificate consists of two inward moving sequences of positions.
No guess about the exterior is needed to join two certificates. -/
namespace DecimalSample

abbrev Strip := Nat → Row

def Runs (x : Strip) (n : Nat) (g : Tape) (t : Nat) : Prop :=
  ∀ i, i < t → Step (x i) (x (i+1)) n (g i)

structure Gate (x : Strip) (n : Nat) (g : Tape) (t : Nat) (l r : Tape) : Prop where
  bounded : ∀ i, i ≤ t → r i < n
  order : ∀ i, i ≤ t → l i ≤ r i
  keepL : ∀ i, i ≤ t → (x i).q (l i) ≠ 9
  keepR : ∀ i, i ≤ t → (x i).q (r i) ≠ 9
  shrink : ∀ i, i < t → Trim (l i) (r i) (l (i+1)) (r (i+1)) (g i)

variable {x y : Strip} {n t i : Nat} {g a b l r : Tape}

theorem Gate.confirm (A : Gate x n g t l r)
    (v : Runs x n g t) (u : Runs y n g t)
    (p : Agree (x 0) (y 0) (l 0) (r 0)) (h : i ≤ t) :
    Solid (x i) (y i) n (l i) (r i) := by
  induction i with
  | zero => exact ⟨A.bounded _ h,A.order _ h,p,A.keepL _ h,A.keepR _ h⟩
  | succ i ih =>
    exact ⟨A.bounded _ h,A.order _ h,confined (v _ h) (u _ h) (ih (by omega))
      (A.shrink _ h),A.keepL _ h,A.keepR _ h⟩

theorem Gate.copy (A : Gate x n g t l r)
    (v : Runs x n g t) (u : Runs y n g t)
    (p : Agree (x 0) (y 0) (l 0) (r 0)) : Gate y n g t l r := by
  refine ⟨A.bounded,A.order,?_,?_,A.shrink⟩
  · intro i f
    rw [← (A.confirm v u p f).same _ (by omega) (A.order _ f)]
    exact A.keepL _ f
  · intro i f
    rw [← (A.confirm v u p f).same _ (A.order _ f) (by omega)]
    exact A.keepR _ f

theorem Gate.nested (A : Gate x n g t l r) (v : Runs x n g t) (h : i ≤ t) :
    l 0 ≤ l i ∧ r i ≤ r 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := ih (by omega)
    have := (A.shrink i h).lo
    have := (A.shrink i h).hi
    have := (v i h).bit
    omega

theorem Runs.drop (v : Runs x n g (t+1)) : Runs x n g t :=
  fun i h => v i (by omega)

/-- The total in a gap separates every initial residue. No condition on
the growth bits is needed beyond the bit shared by the two strips. -/
theorem injective_gap (A : Gate x n g t l a) (B : Gate x n g t b r)
    (v : Runs x n g t) (u : Runs y n g t)
    (P : Agree (x 0) (y 0) (l 0) (a 0)) (Q : Agree (x 0) (y 0) (b 0) (r 0))
    (order : a 0 < b 0) :
    gap (x t) (a t) (b t) % 9 = gap (y t) (a t) (b t) % 9 ↔
    gap (x 0) (a 0) (b 0) % 9 = gap (y 0) (a 0) (b 0) % 9 := by
  have sep (i : Nat) (h : i ≤ t) : a i < b i := by
    have := (A.nested v h).2
    have := (B.nested v h).1
    omega
  have walk (i : Nat) (h : i ≤ t) :
      gap (x i) (a i) (b i) % 9 = gap (y i) (a i) (b i) % 9 ↔
      gap (x 0) (a 0) (b 0) % 9 = gap (y 0) (a 0) (b 0) % 9 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have le : i ≤ t := by omega
      have p := A.shrink i h
      have q := B.shrink i h
      have k := transported (v _ h) (u _ h)
        (A.confirm v u P le) (B.confirm v u Q le)
        (sep i le) (i:=a (i+1)) (j:=b (i+1)) (Nat.lt_of_lt_of_le p.lo p.order)
        p.hi q.lo (Nat.lt_of_le_of_lt q.order q.hi)
      rw [← ih le]
      omega
  exact walk t (Nat.le_refl _)

end DecimalSample
