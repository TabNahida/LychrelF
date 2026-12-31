import QuarterLimit

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem periodicFee (hx : 0<x) (r : Repeats G x 0 p) : Repeats fee x 0 p := by
  have a := (same_period hx).mp r
  intro i h
  have b := a (i+1) (by omega)
  rw [show i+1+p=i+p+1 by omega] at b
  change A (T (O x i)) = A (T (O x (i+p))) at b
  unfold fee
  rw [a i h,r i h,b]

theorem rotate (hx : 0<x) (r : Repeats G x 0 p) (i : Nat) : run (O x i) p = run x p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := last (O x i) p
    rw [run,shift,← periodicFee hx r i (by omega),ih] at h
    change run (T (O x i)) p = _
    omega

theorem after (r : Repeats G x 0 p) (i : Nat) : Repeats G (O x i) 0 p := by
  intro t _
  rw [shift,shift,← Nat.add_assoc]
  exact r _ (by omega)

/-- The period's surplus does not depend on its phase. -/
theorem count (hx : 0<x) (r : Repeats G x 0 p) :
    4*W (O x p) = 4*W x+p+run x p := by
  have a := (same_period hx).mp r 0 (by decide)
  rw [Nat.zero_add] at a
  change A x = A (O x p) at a
  have h := balance hx p
  rw [a] at h
  omega


theorem multiple (hx : 0<x) (r : Repeats G x 0 p) (n : Nat) :
    run x (n*p)=n*run x p := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_mul,Nat.succ_mul,plus,rotate hx r,ih]

theorem crowded (h : ∀ i, 0<run (O x i) 9) (n : Nat) : n≤run x (n*9) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul,plus]
    have a := h (n*9)
    omega

/-- Average over nine complete turns. If the period is longer than
nine times the surplus, there is a quiet interval of length nine. -/
theorem quietTurn (hx : 0<x) (r : Repeats G x 0 p) (low : 9*run x p<p) :
    ∃ i, run (O x i) 9=0 ∧ run (O x (i+p)) 9=0 := by
  have start : ∃ i, run (O x i) 9=0 := by
    apply Classical.byContradiction
    intro e
    have all (i : Nat) : 0<run (O x i) 9 :=
      Nat.pos_of_ne_zero (fun v => e ⟨i,v⟩)
    have b := crowded all p
    rw [Nat.mul_comm,multiple hx r] at b
    omega
  obtain ⟨i,h⟩ := start
  have v := Nat.add_comm 9 p
  have a := congrArg (run (O x i)) v
  rw [plus,plus (O x i) p,shift,shift,rotate hx r,rotate hx r,h] at a
  exact ⟨i,h,by omega⟩

theorem periodGap (hx : 0<x) (r : Repeats G x 0 p) (low : 9*run x p<p) :
    run x p=0 ∨ run x p=3 ∨ 5≤run x p := by
  by_cases hp : 9≤p
  · obtain ⟨i,a,b⟩ := quietTurn hx r low
    have c := gap (at_pos hx i) (n:=p-9) a (by
      rw [shift,shift,Nat.add_sub_of_le hp]; exact b)
    rw [shift] at c
    have e := plus (O x i) 9 (p-9)
    rw [Nat.add_sub_of_le hp,rotate hx r,a,shift] at e
    omega
  · omega

theorem surplus (hx : 0<x) (r : Repeats G x 0 p)
    (e : 4*W (O x p) = 4*W x+p+k)
    (small : k=1 ∨ k=2 ∨ k=4) : p≤9*k := by
  have h := count hx r
  by_cases v : 9*run x p<p
  · have := periodGap hx r v
    omega
  omega

end DecimalRead.Quarter
