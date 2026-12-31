import DeficitPeriod

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Exactly the p-period constraints on n consecutive additions. -/
def cycle (x p n : Nat) := ∀ i, i+p<n → G (O x i) = G (O x (i+p))

theorem cycle.wrap (h : cycle x p n) (hx : 0<x) (hi : i+p+9≤n) :
    A (O x i) = A (O x (i+p)) := by
  apply growth_sum (at_pos hx _) (at_pos hx _)
  intro j hj
  rw [shift,shift,show i+p+j=i+j+p by omega]
  exact h _ (by omega)

theorem cycle.total (h : cycle x p n) (hx : 0<x) (hi : p+9≤n) :
    2*W (O x p) + run x p = 2*W x+p := by
  have a := h.wrap hx (i:=0) (by omega)
  rw [Nat.zero_add] at a
  change A x = A (O x p) at a
  have u := balance hx p
  rw [a] at u
  omega

theorem cycle.shiftCost (h : cycle x p n) (hx : 0<x) (hi : i+p+9≤n) :
    run (O x i) p = run x p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := h.wrap hx (i:=i+1) hi
    rw [show i+1+p=i+p+1 by omega] at a
    change A (T (O x i))=A (T (O x (i+p))) at a
    have b : tax (O x i)=tax (O x (i+p)) := by
      unfold tax
      rw [a,h.wrap hx (i:=i) (by omega),h i (by omega)]
    have e := last (O x i) p
    rw [run,shift,←b,ih (by omega)] at e
    change run (T (O x i)) p = _
    omega

def OneTurn (x p : Nat) := G x=0 ∧ ∀ i, i<p → G (O x (i+1))=i%2

/-- A turn closed at both A and G, starting at its sole positive payment. -/
theorem fromStep (hx : 0<x) (hp : 13≤p) (e : run x p=1) (f : tax x=1)
    (ha : A x=A (O x p)) (hg : G x=G (O x p)) : OneTurn x p := by
  have initial := departure hx hp e
  have first : A x=4 := by omega
  have step (j : Nat) (hj : j<p) :
      tax (O x j)=0 ∨ (A (O x j)=4 ∧ A (T (O x j))=8) := by
    cases j with
    | zero => exact initial
    | succ j =>
      have a := monotone x (show j+1+1≤p by omega)
      rw [last] at a
      have b := monotone x (show 1≤j+1 by omega)
      change tax x + 0 ≤ _ at b
      left
      omega
  have clear (j : Nat) (hj : j≤p) : trapped (A (O x j))=false := by
    suffices v : ∀ d, ∀ k, k+d=p → trapped (A (O x k))=false from v (p-j) j (by omega)
    intro d
    induction d with
    | zero =>
      intro k eq
      rw [show k=p by omega,←ha,first]
      decide
    | succ d ih =>
      intro k eq
      apply Bool.eq_false_iff.mpr
      intro t
      have z := ((move (at_pos hx k) (step k (by omega))).1 t).1
      change trapped (A (O x (k+1)))=true at z
      rw [ih (k+1) (by omega)] at z
      contradiction
  have z (j : Nat) (hj : j<p) := fun u =>
    (move (at_pos hx j) (step j hj)).2 u (clear (j+1) hj)
  have mid (j : Nat) (hj : j≤p) : inside (A (O x j))=true := by
    induction j with
    | zero =>
      change inside (A x)=true
      rw [first]
      decide
    | succ j ih => exact (z j hj (ih (by omega))).1
  have bit (j : Nat) (hj : j≤p) : G (O x j)=A (O x j)/10 := by
    by_cases b : j=p
    · rw [b,←ha,←hg]
      exact (z 0 (by omega) (mid 0 (by omega))).2.1
    exact (z j (by omega) (mid j hj)).2.1
  have a := (z 0 (by omega) (mid 0 (by omega))).2.2
  have t : tax (O x 0) = 1 := f
  have g : G (O x 0)=0 := by omega
  refine ⟨g,?_⟩
  intro i
  induction i with
  | zero =>
    intro _
    have u := bit (0+1) (by omega)
    change G (O x (0+1))=A (T (O x 0))/10 at u
    omega
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have b := (z (i+1) hi (mid (i+1) (by omega))).2.2
    have c := bit (i+1+1) hi
    change G (O x (i+1+1))=A (T (O x (i+1)))/10 at c
    have v := monotone x (show i+1+1 ≤ p by omega)
    rw [last] at v
    have d := monotone x (show 1 ≤ i+1 by omega)
    change tax x + 0 ≤ _ at d
    omega

/-- Two turns and eight more growth bits suffice. -/
theorem finiteShape (hx : 0<x) (hp : 13≤p) (h : cycle x p n) (hn : 2*p+8≤n)
    (w : 2*W (O x p) + 1=2*W x+p) :
    ∃ i, i<p ∧ OneTurn (O x i) p := by
  have a := h.total hx (by omega)
  have u : run x p=1 := by omega
  obtain ⟨i,lt,f⟩ := findStep u
  refine ⟨i,lt,fromStep (at_pos hx i) hp ((h.shiftCost hx (by omega)).trans u) f ?_ ?_⟩
  · rw [shift]; exact h.wrap hx (by omega)
  · rw [shift]; exact h i (by omega)

end DecimalRead.Deficit
