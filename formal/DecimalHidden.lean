import SignalFold

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {i j e f l r : Nat} {g z t₁ t₂ : Int} {p q₁ q₂ : Nat → Nat}

def fold (n : Nat) (p : Nat → Nat) (j : Nat) :=
  if j<53*n then p j else 1-p (j-53*n)

theorem front_fold (p : Nat → Nat) (r : j<(rounds n).length) :
    fold n p j=p j := by
  rw [len] at r
  simp [fold,r]

theorem fold_valid (a : Tape n q₁) : Tape (2*n) (fold n q₁) := by
  intro j h
  unfold fold
  split
  · exact a j (by omega)
  omega

theorem reverse_fold (a : Tape n q₁) (b : Tape n q₂) (r : j<(rounds n).length) :
    skip (rounds n).length (forcing (fold n q₁) (fold n q₂)) j =
    -forcing q₁ q₂ j := by
  rw [len] at r ⊢
  have y := a j r
  have z := b j r
  simp [skip,forcing,diff,fold,show ¬j+53*n<53*n by omega]
  omega

theorem folded_split (a : Tape n q₁) (b : Tape n q₂)
    (s : Split n q₁ q₂) (e : Bez m (K n)) :
    passes (2*n) m (fold n q₁) (fold n q₂) := by
  obtain ⟨z,p⟩ := swing_split s
  obtain ⟨k,g⟩ := p.byUnit (x:=diff q₁ q₂) e 11
  rw [Int.mul_neg] at g
  have g' := g.negative
  rw [Int.neg_neg] at g'
  refine ⟨k*z,?_⟩
  rw [doubled]
  apply Flow.append (b:=-(k*z))
  · apply g.change
    intro i r
    simp only [forcing,diff,front_fold _ r]
  exact g'.change (fun _ r => (reverse_fold a b r).symm)

theorem concealed (a : Tape n q₁) (b : Tape n q₂)
    (s : Encoded n q₁) (t : Encoded n q₂) (e : Bez m (K n)) :
    passes (2*n) m (fold n q₁) (fold n q₂) :=
  folded_split a b (split_encoded s t) e

def Member (n i : Nat) (u : Nat → Nat) :=
  Tape n u ∧ code (rounds n) u=i ∧ Encoded n u

theorem construct (n : Nat) (b : i<2^(32*n)) : ∃ u, Member n i u := by
  obtain ⟨u,z,q,r,s⟩ := build n b
  exact ⟨u,q,r,z,s⟩

/-- The previously visible modulus has no overlap with the new one. -/
theorem disjoint (h : 0<n) : Bez (8*N n) (K n) := by
  have a : Bez 8 (K n) := (unit_two h).pow 3
  apply a.times
  have b := (unit_two h).times (left_unit n)
  exact b.force (s:=1) (t:=1) (by unfold K N;omega)

/-- A family indexed by all addresses. No two different addresses
can actually be glued. Nevertheless they pass every modulus coprime
to the new factor simultaneously. -/
theorem lower (h : 0<n) :
    ∃ book : Nat → Nat → Nat,
      (∀ i, i<2^(32*n) → Tape (2*n) (book i) ∧ code (rounds n) (book i)=i) ∧
      ∀ i j, i<2^(32*n) → j<2^(32*n) →
        (∀ m, Bez m (K n) → passes (2*n) m (book i) (book j)) ∧
        ((∃ q, Stripe (2*n) (book i) (book j) q) ↔ i=j) := by
  classical
  let base' (i : Nat) := if e : i<2^(32*n) then Classical.choose (construct n e)
    else fun _ => 0
  have info (i : Nat) (e : i<2^(32*n)) : Member n i (base' i) := by
    simp only [base',dite_eq_left e]
    exact Classical.choose_spec (construct n e)
  let book (i : Nat) := fold n (base' i)
  have ready (i : Nat) (e : i<2^(32*n)) :
      Tape (2*n) (book i) ∧ code (rounds n) (book i)=i :=
    ⟨fold_valid (info i e).1,
      (code_congr (fun _ r => front_fold _ r)).trans (info i e).2.1⟩
  refine ⟨book,ready,?_⟩
  intro i j r s
  obtain ⟨a,_,b⟩ := info i r
  obtain ⟨u,_,v⟩ := info j s
  refine ⟨fun _ e => concealed a u b v e,?_⟩
  constructor
  · rintro ⟨q,g⟩
    have y := (identical (by omega) g).1
    rw [←(ready i r).2,←(ready j s).2]
    exact code_congr (fun j e => y j (by rw [len] at e;omega))
  rintro rfl
  exact ⟨_,realize (ready i r).1 (fun _ _ => rfl)⟩

/-- Matching upper and lower bounds in the form of an injection on
each congruence class and a family attaining every address. -/
theorem sharp (h : 0<n) :
    (∀ u, Tape (2*n) u → code (rounds n) u<2^(32*n)) ∧
    (∀ u v, Tape (2*n) u → Tape (2*n) v → passes (2*n) (8*N n) u v →
      code (rounds n) u=code (rounds n) v → Matches (2*n) u v) ∧
    ∃ book : Nat → Nat → Nat,
      (∀ i, i<2^(32*n) → Tape (2*n) (book i) ∧ code (rounds n) (book i)=i) ∧
      ∀ i j, i<2^(32*n) → j<2^(32*n) →
        passes (2*n) (8*N n) (book i) (book j) ∧
        (∀ m, Bez m (K n) → passes (2*n) m (book i) (book j)) ∧
        ((∃ q, Stripe (2*n) (book i) (book j) q) ↔ i=j) := by
  obtain ⟨book,ready,g⟩ := lower h
  refine ⟨fun _ a => code_range a,fun _ _ a b => upper h a b,book,ready,?_⟩
  intro i j a b
  have y := g i j a b
  exact ⟨y.1 _ (disjoint h),y⟩

end DecimalSignal
