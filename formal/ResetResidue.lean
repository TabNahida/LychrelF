import ResetFinite

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


open Middle (pair low high next)
open DecimalSignal (At)

/-- Both sides read in the same direction. Modulo eleven the
contribution of every internal low carry cancels. -/
theorem cancel (h : j≤W x) :
    raw (next 10 x) j % 11 = (heads x j + raw x j + (cut x j).c) % 11 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have c := (DecimalStrip.at_cell (x:=x) (j:=j) h).2.2.2.2
    specialize ih (by omega)
    rw [raw,raw,heads]
    unfold pair at *
    omega

theorem residue (p : 0<x) (h : j≤W x) (a : At x j) :
    (raw (next 10 x) j + 1)%11 =
      ((factor x+1)*(heads x j + (cut x j).c))%11 := by
  have m := value p h a
  have n := cancel h
  rcases DecimalStrip.factor_cases x with f|f <;> simp only [f] at m ⊢ <;> omega

def Ready (x j : Nat) := (raw x j + 1)%11 = 0

theorem stable (p : 0<x) (h : j≤W x) (a : At x j)
    (s : factor x=10 ∨ Ready x j) : Ready (next 10 x) j := by
  have n := residue p h a
  have m := value p h a
  unfold Ready at *
  rcases DecimalStrip.factor_cases x with f|f <;> simp only [f] at m n <;> omega

theorem after_gain (p : 0<x) (a : j≤W x) (l : ∀ t, At (O x t) j)
    (h : 5≤t) : Ready (O x t) j := by
  obtain ⟨i,b,c⟩ := DecimalStrip.next_gain p 0
  rw [Nat.zero_add] at c
  have u (k) := stable (DecimalStrip.pos p k)
    (Nat.le_trans a (DecimalStrip.room p k)) (l k)
  suffices z : ∀ k, i<k → Ready (O x k) j from z t (by omega)
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro w
    apply u k
    by_cases e : k=i
    · subst k; exact Or.inl c
    exact Or.inr (ih (by omega))

theorem lead_lo (p : 0<x) (e : factor x=10) : 9≤pair ten x 0 := by
  have c := (DecimalStrip.at_cell (Middle.width_pos ten p)).2.2.2.1
  rw [e,root p] at c
  have u : 0<next 10 x := DecimalStrip.pos p 1
  have m := Middle.leading ten u
  dsimp only at c
  omega

theorem cancel_head (s : ∀ i, 0<i → i≤j → pair ten x i=pair ten y i)
    (e : (raw x (j+1)+1)%11=(raw y (j+1)+1)%11) :
    pair ten x 0 %11=pair ten y 0 %11 := by
  induction j with
  | zero => simp only [raw] at e; omega
  | succ j ih =>
    have t := s (j+1) (by omega) (by omega)
    change (10*raw x (j+1)+pair ten x (j+1)+1)%11=
      (10*raw y (j+1)+pair ten y (j+1)+1)%11 at e
    rw [t] at e
    exact ih (fun i r w => s i r (by omega)) (by omega)

/-- At a gain after the first one, the interior j-2 pairs determine
both omitted endpoints. -/
theorem omit_ends (p : 0<x) (q : 0<y) (a : n+2≤W x) (b : n+2≤W y)
    (l : At x (n+2)) (h : At y (n+2)) (f : factor x=10) (g : factor y=10)
    (r : Ready x (n+2)) (t : Ready y (n+2))
    (s : ∀ i, i<n → pair ten x (i+1)=pair ten y (i+1)) :
    Same (n+2) x y := by
  have right : pair ten x (n+1)=pair ten y (n+1) :=
    (DecimalSignal.previous a l f).trans (DecimalSignal.previous b h g).symm
  have m (i) (hi : 0<i) (w : i≤n+1) : pair ten x i=pair ten y i := by
    cases i with
    | zero => omega
    | succ i =>
      by_cases z : i=n
      · subst i; exact right
      exact s i (by omega)
  have left := cancel_head m (r.trans t.symm)
  have u := lead_lo p f
  have v := lead_lo q g
  have e := at_most x 0
  have z := at_most y 0
  intro i w
  by_cases i0 : i=0
  · subst i; omega
  exact m _ (by omega) (by omega)

end DecimalReset
