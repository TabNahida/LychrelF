import RefineReal

namespace DecimalRead.Refinement
open Guard.Budget (ten hiBound qBound price center potential refCode cost bound preserved
  midStep zeros)
open Middle (pair upper)
set_option maxHeartbeats 3000000
variable {x d h t k n u : Nat} {q : Word}

/-- Spend a zero pair only when one of the two carries reaches the cut.
The three sums behind the cut are recomputed on the next sum word. -/
theorem Buffer.advance (a : Buffer q x k d) (b : h<2) (paid : (3+fee q x k)/5 ≤ k) :
    ∃ j, j≤k ∧ Buffer (successor q d h d) (T x) (k-j) d ∧
      5*j+fee (successor q d h d) (T x) (k-j) ≤ 3+fee q x k := by
  obtain ⟨y,hp,e,z,c⟩ := a.real b
  have r := a.room
  subst q
  rw [fee_eq r] at paid ⊢
  have bill := (bound c).2
  have ok : cost y x k ≤ k := by omega
  have fresh : W (T x)+(k-cost y x k)+3 ≤ d := by
    rw [gain a.pos]
    have g : G x ≤ cost y x k := Nat.le_max_left _ _
    omega
  rw [← z,successor_eq hp (Nat.le_refl d)]
  refine ⟨cost y x k,ok,buffered (preserved c ok) fresh,?_⟩
  rw [fee_eq fresh]
  rw [midStep c ok] at bill
  exact bill

def initialFee (x : Nat) := price (refCode x) (center 0 0 0)

theorem fee_start (r : W x+k+3 ≤ d) : fee (read x d) x k = initialFee x := by
  have outside : ∀ i, W x ≤ i → i<d → read x d i = 0 := by
    intro i a b
    obtain ⟨v,w⟩ := zeros x i a
    rw [inside x b,pair,v,w]
  dsimp only [fee,initialFee]
  rw [outside _ (by omega) (by omega),outside _ (by omega) (by omega),
    outside _ (by omega) (by omega)]

theorem begin_buffer (hx : 0<x) (r : W x+k+3 ≤ d) :
    Buffer (read x d) x k d := by
  refine ⟨hx,r,?_,shorter x (Nat.le_refl _),?_⟩
  · intro i l
    rw [inside x l]
    exact qBound x i
  intro i l
  exact inside x (by omega)

/-- The temporary integer used for each edge can change at every step.
The carried information is the common prefix, the remaining number of
zeros and the potential, all functions of the current sum word. -/
theorem budget_path (hx : 0<x) (r : W x+k+3 ≤ d)
    (limit : (3*t+initialFee x)/5 ≤ k)
    (p : reachable (free d) (read x d) t q) :
    ∃ u, u≤k ∧ Buffer q (O x t) (k-u) d ∧
      5*u+fee q (O x t) (k-u) ≤ 3*t+initialFee x := by
  induction t generalizing q with
  | zero =>
    rw [reachable] at p
    subst q
    refine ⟨0,by omega,begin_buffer hx r,?_⟩
    change 0 + fee (read x d) x k ≤ 0 + initialFee x
    rw [fee_start r]
    exact Nat.le_refl _
  | succ t ih =>
    obtain ⟨v,h,path,b,_,eq⟩ := p
    obtain ⟨u,le,c,bill⟩ := ih (by omega) path
    obtain ⟨j,l,a,y⟩ := c.advance b (by omega)
    subst q
    refine ⟨u+j,by omega,?_,?_⟩
    · rw [← Nat.sub_sub]
      exact a
    · rw [← Nat.sub_sub]
      change 5*(u+j)+fee (successor v d h d) (T (O x t)) (k-u-j) ≤ _
      omega

theorem budget_complete (hx : 0<x) (r : W x+k+3 ≤ d)
    (limit : (3*(n-1)+initialFee x)/5 ≤ k) :
    Clear x d n ↔ ∀ j, j<n → O x (j+1) ≠ Ordinary.rev 10 (O x (j+1)) := by
  refine ⟨fun a j l => all_splits a hx rfl l,?_⟩
  intro clean j l q h b a
  obtain ⟨u,_,c,_⟩ := budget_path hx r (t:=j) (by omega) a.1
  have := c.room
  apply clean j l
  apply enough (at_pos hx j) c.small b a.2.1 (by omega)
  intro i _ e
  exact c.fit i (by omega)

theorem start_bound (hx : 0<x) : initialFee x ≤ 6 := by
  have p := Middle.outer_pos ten hx
  have a := qBound x 0
  have b := qBound x 1
  have sel := Guard.Budget.every (Guard.Budget.every Guard.Budget.checkedX b)
    (i:=pair ten x 0-1) (by omega)
  rw [Nat.sub_add_cancel p] at sel
  have c : refCode x < 25 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp sel).1
  have all : Guard.Budget.allBelow 25
    (fun r => decide (price r (center 0 0 0) ≤ 6)) = true := by decide +kernel
  exact of_decide_eq_true (Guard.Budget.every all c)

theorem start196 : initialFee 196 = 4 := by
  rw [initialFee,Guard.Budget.code196]
  decide +kernel

theorem three_fifths (hx : 0<x) (r : W x + (3*(n-1)+6)/5 + 3 ≤ d) :
    Clear x d n ↔ ∀ j, j<n → O x (j+1) ≠ Ordinary.rev 10 (O x (j+1)) :=
  budget_complete hx r (by have := start_bound hx; omega)

theorem three_fifths196 (r : (3*(n-1)+4)/5 + 6 ≤ d) :
    Clear 196 d n ↔ ∀ j, j<n → O 196 (j+1) ≠ Ordinary.rev 10 (O 196 (j+1)) := by
  have w : W 196 = 3 := by decide +kernel
  apply budget_complete (k:=(3*(n-1)+4)/5) (by decide) (by omega)
  rw [start196]
  exact Nat.le_refl _

end DecimalRead.Refinement
