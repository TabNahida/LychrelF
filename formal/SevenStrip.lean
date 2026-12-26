import SevenGraph

/-!
A finite interval of time at a cut. Every table has one row for each
time, including both endpoints. A vertex gets a new name and a colour.
0 cannot be reached from the left, 3 cannot extend to the right, and
1 or 2 are retained. At an exterior edge, colour 1 cannot rise to 2.
The 16 bits at position 16u of row t encode vertex u at time t.
Its low two bits are the colour and the other bits are the new name.
This proves that the retained paths require at least one more layer.
For the last table this test is required on every edge.
-/
namespace Seven.Strip

abbrev Row := Nat → List Arc

structure Block where
  n : Nat
  codes : List Nat

def code (b : Block) (t u : Nat) :=
  (b.codes.getD t 0 >>> (16*u)) % 65536

def shade (b : Block) (t u : Nat) := code b t u % 4
def name (b : Block) (t u : Nat) := code b t u / 4

def checkEdge (b : Block) (last : Bool) (t : Nat) (e : Arc) : Bool :=
  let i := shade b t e.u
  let j := shade b (t+1) e.v
  decide ((t = 0 → i = 1 ∨ i = 3) ∧
          (t+1 = b.n → j = 0 ∨ j = 2) ∧
          (0 < i → 0 < j) ∧ (j < 3 → i < 3) ∧
          (i = 1 → j = 2 → last = false ∧ (e.label.c ≠ 0 ∨ e.label.w ≠ e.label.g)))

def again (b : Block) (t : Nat) (e : Arc) : Option Arc :=
  let i := shade b t e.u
  let j := shade b (t+1) e.v
  if 0 < i ∧ j < 3 then
    some ⟨name b t e.u,name b (t+1) e.v,e.label,e.mark⟩
  else none

def keep (es : Row) (b : Block) : Row :=
  fun t => (es t).filterMap (again b t)

def inspect (es : Row) (bound : Nat) : List Block → Bool
  | [] => false
  | b::bs =>
    decide (0 < b.n ∧ b.n ≤ bound) &&
    (List.range b.n).all (fun t => (es t).all (checkEdge b bs.isEmpty t)) &&
    (bs.isEmpty || inspect (fun t => expand false (keep es b t)) b.n bs)

def Path (es : Row) (n : Nat) (a : Nat → Label) (m : Nat → Bool) : Prop :=
  ∃ id : Nat → Nat, ∀ t, t < n → (⟨id t,id (t+1),a t,m t⟩ : Arc) ∈ es t

def Outside (a : Nat → Label) (n : Nat) : Prop :=
  ∀ t, t < n → (a t).c = 0 ∧ (a t).w = (a t).g

theorem advance {es : Row} {n : Nat} {a : Nat → Label} {m : Nat → Bool}
    {b : Block} {last : Bool}
    (h : Path es n a m) (len : 0 < b.n ∧ b.n ≤ n)
    (ok : (List.range b.n).all (fun t => (es t).all (checkEdge b last t)) = true) :
    last = false ∧ ¬ Outside a b.n ∧ Path (keep es b) b.n a m := by
  obtain ⟨id,edge⟩ := h
  let col := fun t => shade b t (id t)
  have step (t : Nat) (lt : t < b.n) :
      (t = 0 → col t = 1 ∨ col t = 3) ∧
      (t+1 = b.n → col (t+1) = 0 ∨ col (t+1) = 2) ∧
      (0 < col t → 0 < col (t+1)) ∧ (col (t+1) < 3 → col t < 3) ∧
      (col t = 1 → col (t+1) = 2 → last = false ∧ ((a t).c ≠ 0 ∨ (a t).w ≠ (a t).g)) := by
    have valid := List.all_eq_true.mp ok t (List.mem_range.mpr lt)
    exact of_decide_eq_true (List.all_eq_true.mp valid _ (edge t (by omega)))
  have pos (t : Nat) (ht : t ≤ b.n) : 0 < col t := by
    induction t with
    | zero => have := (step 0 len.1).1 rfl; omega
    | succ t ih => exact (step t ht).2.2.1 (ih (by omega))
  have small (u : Nat) (hu : u ≤ b.n) : col (b.n-u) < 3 := by
    induction u with
    | zero =>
      have := (step (b.n-1) (by omega)).2.1 (by omega)
      rw [show b.n-1+1 = b.n by omega] at this
      rw [Nat.sub_zero]
      omega
    | succ u ih =>
      apply (step (b.n-(u+1)) (by omega)).2.2.2.1
      rw [show b.n-(u+1)+1 = b.n-u by omega]
      exact ih (by omega)
  have range (t : Nat) (lt : t ≤ b.n) : 0 < col t ∧ col t < 3 := by
    have := small (b.n-t) (by omega)
    rw [show b.n-(b.n-t) = t by omega] at this
    exact ⟨pos t lt,this⟩
  have jump : ∃ t, t < b.n ∧ col t = 1 ∧ col (t+1) = 2 := by
    apply Classical.byContradiction
    intro miss
    have one (t : Nat) (lt : t ≤ b.n) : col t = 1 := by
      induction t with
      | zero => have := (step 0 len.1).1 rfl; have := range 0 lt; omega
      | succ t ih =>
        have := range (t+1) lt
        have not2 : col (t+1) ≠ 2 := fun e => miss ⟨t,lt,ih (by omega),e⟩
        omega
    have := (step (b.n-1) (by omega)).2.1 (by omega)
    rw [one _ (by omega)] at this
    omega
  obtain ⟨t,lt,i,j⟩ := jump
  have u := (step t lt).2.2.2.2 i j
  refine ⟨u.1,?_,fun t => name b t (id t),?_⟩
  · intro ends
    have h := ends t lt
    exact u.2.elim (fun f => f h.1) (fun f => f h.2)
  · intro t ht
    refine List.mem_filterMap.mpr ⟨_,edge t (by omega),?_⟩
    have lo : 0 < shade b t (id t) := (range t (by omega)).1
    have hi : shade b (t+1) (id (t+1)) < 3 := (range (t+1) ht).2
    simp [again,lo,hi]

/-- At any depth the length may be shortened on the right. -/
theorem impossible {es : Row} {n : Nat} {a : Nat → Nat → Label} {m : Nat → Bool}
    {j : Nat} (bs : List Block) (h : Path es n (a j) m)
    (ok : inspect es n bs = true) (ends : Outside (a 0) n)
    (lift : ∀ {r : Row} {d k : Nat}, d < j → k ≤ n → Path r k (a (d+1)) m →
      Path (fun t => expand false (r t)) k (a d) m) : False := by
  induction bs generalizing es n j with
  | nil => contradiction
  | cons b bs ih =>
    rw [inspect,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨last,no,w⟩ := advance h ok.1.1 ok.1.2
    rw [last,Bool.false_or] at ok
    cases j with
    | zero => exact no (fun t lt => ends t (by omega))
    | succ j =>
      apply ih (j:=j) (lift (Nat.lt_succ_self _) ok.1.1.2 w) ok.2
      · exact fun t lt => ends t (by omega)
      · exact fun hd hk => lift (by omega) (by omega)

def first : Row := fun t =>
  if t = 7 then (expand true initial).filter (·.mark) else expand true initial

end Seven.Strip
