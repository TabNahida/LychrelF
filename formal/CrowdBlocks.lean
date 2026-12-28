import CrowdCount
/-! Constant blocks of extreme sums shorten from the left on growth,
unless a whole interval was active. Conversely, an extreme block can
lose at most one position at each end per step, regardless of growth. -/
namespace DecimalCrowds
open DecimalRoots
open Middle (lower upper)
variable {x i j a b l h t u : Nat}

def Bar (x i l : Nat) := ∃ a, i=a+l ∧ Solid x a (l+1)
def Edge (x i l : Nat) := Bar x i l ∧ ¬ Bar x i (l+1)
def Short (x i l : Nat) := ¬ Bar x i l
def Cold (x i l : Nat) := ¬ ∃ a, a ≤ i ∧ i ≤ a+l ∧ Solid x a (l+1)

theorem sub {l m : Nat} (s : Solid x a l) (lo : a≤b) (hi : b+m≤a+l) :
    Solid x b m := by
  obtain ⟨z,f,k⟩ := s
  refine ⟨z,f,fun j hj => ?_⟩
  rw [show b+j=a+(b+j-a) by omega]
  exact k _ (by omega)

theorem at_idx (s : Solid x a l) (lo : a≤i) (hi : i<a+l) : Fixed (Q x i) := by
  obtain ⟨z,f,k⟩ := s
  rw [show i=a+(i-a) by omega,k _ (by omega)]
  exact f

theorem live_at (s : Live x a l) (lo : a≤i) (hi : i<a+l) : Active (Q x i) := by
  rw [show i=a+(i-a) by omega]
  exact s _ (by omega)

theorem apart {q : Nat} (f : Fixed q) (z : Active q) : False := by
  unfold Fixed at f
  unfold Active at z
  omega

theorem bar_small (h : Bar x i l) (u : j ≤ l) : Bar x i j := by
  obtain ⟨a,e,s⟩ := h
  exact ⟨i-j,by omega,sub s (by omega) (by omega)⟩

theorem cold_short (h : Cold x i l) : Short x i l := by
  rintro ⟨a,h1,h2⟩
  exact h ⟨a,by omega,by omega,h2⟩

theorem zero_iff : Short x i 0 ↔ Active (Q x i) := by
  constructor
  · intro z
    have g : ¬ Fixed (Q x i) := fun e => z ⟨i,rfl,Q x i,e,fun j hj => by
      rw [show j=0 by omega]; rfl⟩
    have := qb x i
    unfold Fixed at g
    unfold Active
    omega
  · rintro y ⟨a,e,s⟩
    exact apart (at_idx s (by omega) (by omega)) y

-- The index of the rightmost member stays fixed on pullback.
theorem retreat (p : 0<x) (room : i < W x) (s : Bar (T x) i l) :
    Bar x i (l+E x) ∨ ∃ b, i=b+l ∧ Live x b (l+1) := by
  obtain ⟨j,hj,s⟩ := s
  have r : E x ≤ j := by
    apply Classical.byContradiction
    intro v
    have := eb x
    have e : E x=1 := by omega
    have u : H (T x) 0 = 1 := (Middle.grows ten x p).2 e
    have f := at_idx s (i:=0) (by omega) (by omega)
    have := wl (T x) 0
    unfold Fixed at f
    rw [total] at f
    omega
  let a := j-E x
  have aj : j=a+E x := by unfold a; omega
  have step (n : Nat) (v : n+1<l+E x+1) :
      kind (Q x (a+n)) = kind (Q x (a+(n+1))) := by
    rw [← Nat.add_assoc]
    have := eb x
    by_cases e : E x=1
    · apply shifted (by omega) e
      exact at_idx s (by omega) (by omega)
    · have e0 : E x=0 := by omega
      obtain ⟨z,f,w⟩ := s
      apply level (by omega) e0
      · rw [show a+n=j+n by omega,w n (by omega)]; exact f
      · rw [show a+n+1=j+(n+1) by omega,show a+n=j+n by omega,
            w n (by omega), w (n+1) (by omega)]
  rcases uniform step with good|live
  · exact Or.inl ⟨a,by omega,good⟩
  · exact Or.inr ⟨j,hj,fun z hz => live_at live (by omega) (by omega)⟩

theorem middle (w : i+2<W x) {q : Nat} (f : Fixed q)
    (a : Q x i=q) (b : Q x (i+1)=q) (c : Q x (i+2)=q) :
    Q (T x) (i+1)=q := by
  have ll := lo x i
  have lm := lo x (i+1)
  have hm := hi x (i+1) (by omega)
  have hl := hi x i (by omega)
  have hr := hi x (i+2) w
  rw [show i+1+1=i+2 by omega] at lm hm
  rw [show i+2+1=i+3 by omega] at hr
  have := eb x
  have := lb x i
  have := lb x (i+1)
  have := lb x (i+2)
  have := ub x i
  have := ub x (i+1)
  have := ub x (i+2)
  have := ub x (i+3)
  have := wl (T x) i
  have := wl (T x) (i+1)
  have d0 := wh (T x) i
  have d1 := wh (T x) (i+1)
  have d2 := wh (T x) (i+2)
  have d3 := wh (T x) (i+3)
  rw [total]
  unfold Fixed at f
  by_cases e : E x = 0
  · simp only [e,Nat.add_zero] at hl hm hr
    omega
  · have e1 : E x=1 := by omega
    simp only [e1] at hl hm hr
    change Q x (i+1)+upper ten x (i+2)=10*upper ten x (i+1)+H (T x) (i+2) at hm
    rw [show i+2+1=i+3 by omega] at hr
    omega

theorem erosion (w : a+l+3≤W x) (s : Solid x a (l+3)) :
    Solid (T x) (a+1) (l+1) := by
  obtain ⟨q,f,d⟩ := s
  refine ⟨q,f,fun j hj => ?_⟩
  rw [show a+1+j=a+j+1 by omega]
  apply middle (by omega) f (d j (by omega))
  · rw [Nat.add_assoc]; exact d _ (by omega)
  · rw [Nat.add_assoc]; exact d _ (by omega)

theorem shrink (x t h a l : Nat) (w : a+l+1≤W (O x t)) (fit : 2*h≤l)
    (s : Solid (O x t) a (l+1)) :
    Solid (O x (t+h)) (a+h) (l-2*h+1) := by
  induction h with
  | zero => simpa
  | succ h ih =>
    have q := ih (by omega)
    have b : W (O x t) ≤ W (O x (t+h)) := by
      rw [show O x (t+h) = O (O x t) h from VanLandingham.append_at ten rfl _]
      exact (width_between _ _).1
    rw [show t+(h+1)=t+h+1 by omega,succ,show a+(h+1)=a+h+1 by omega]
    apply erosion (by omega)
    rwa [show l-2*(h+1)+3=l-2*h+1 by omega]

-- A new block with right end i demands an active strip the step before
-- it. Any earlier long block covering its centre would survive there.
theorem exclusion (ii : i+l<W x) (small : 2*h≤l) (endp : i=a+l)
    (all : Live (O x (t+h)) a (l+1)) :
    Cold (O x t) (i-l/2) l := by
  rintro ⟨b,lo,hi,s⟩
  have w := (width_between x t).1
  have u := shrink x t h b l (by omega) small s
  let j := max (a) (b+h)
  have v : Fixed (Q (O x (t+h)) j) := by
    apply at_idx u <;> unfold j <;> omega
  exact apart v (live_at all (by unfold j; omega) (by unfold j; omega))

end DecimalCrowds
