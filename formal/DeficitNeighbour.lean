import DecimalDeficit

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem startBit (hx : 0<x) (a : A x=8) : G x=0 := by
  have h := gate hx
  have u := hiBound x 1
  rw [a] at h
  unfold up at h
  omega

theorem beforeBreak (hx : 0<x) (hn : 12≤n) (even : n%2=0) (free : run x n=0) (endSum : A (O x n)=4) :
    ∀ j, j<n → G (O x j)=j%2 := by
  have z (i : Nat) (hi : i<n) :=
    move (at_pos hx i) (Or.inl (none free i hi))
  have clear (j : Nat) (hj : j≤n) : trapped (A (O x j))=false := by
    suffices v : ∀ d, ∀ k, k+d=n → trapped (A (O x k))=false from v (n-j) j (by omega)
    intro d
    induction d with
    | zero =>
      intro k eq
      rw [show k=n by omega,endSum]
      decide
    | succ d ih =>
      intro k eq
      apply Bool.eq_false_iff.mpr
      intro t
      have e := ((z k (by omega)).1 t).1
      change trapped (A (O x (k+1)))=true at e
      rw [ih (k+1) (by omega)] at e
      exact Bool.noConfusion e
  have h := monotone x hn
  have init := twelve hx (by omega : run x 12=0)
  have upTo (j : Nat) (hj : j≤n) :
      inside (A (O x j))=true ∧ A (O x j)/10=(A x/10+j)%2 := by
    induction j with
    | zero =>
      change inside (A x)=true ∧ A x/10=(A x/10+0)%2
      rcases init with u|u <;> rw [u] <;> decide
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨c,d,e⟩ := (z j hj).2 a (clear (j+1) hj)
      refine ⟨c,?_⟩
      have f := none free j hj
      change A (T (O x j))/10=_
      omega
  have a := (upTo n (by omega)).2
  rw [endSum] at a
  intro j hj
  obtain ⟨u,v⟩ := upTo j (by omega)
  rw [((z j hj).2 u (clear (j+1) hj)).2.1,v]
  omega

theorem notAlone (hx : 0<x) (c : tax (O x 120)=1) (u : NoBreak) :
    0<run x 120 ∨ 0<run (O x 121) 131 := by
  by_cases hl : run x 120=0
  · by_cases hr : run (O x 121) 131=0
    · have tiny := monotone (O x 121) (show 12≤131 by decide)
      have e : run (O x 120) 13=1 := by
        rw [run,c]
        change 1+run (O x 121) 12=1
        omega
      obtain ⟨a,b⟩ := isolated (at_pos hx 120) c e
      apply False.elim
      apply u _ hx
      have g := gate (at_pos hx 120)
      rw [a] at g
      have m := hiBound (O x 120) 1
      unfold up at g
      refine ⟨beforeBreak hx (by decide) (by decide) hl a,by omega,?_⟩
      intro i hi
      rw [←shift]
      induction i with
      | zero => exact startBit (at_pos hx 121) b
      | succ i ih =>
        have z := monotone (O x 121) (show i+12≤131 by omega)
        rw [plus] at z
        have k := freeBlock (at_pos (at_pos hx 121) i) (by omega)
        have y := ih (by omega)
        change G (T (O (O x 121) i))=_
        omega
    right; omega
  left; omega

/-- An interior hit requires at least two positive payments nearby.
The hit is the 121st output, leaving 142 further additions. -/
theorem twoForHit (hx : 0<x) (v : Visit (O x 120)) (u : NoBreak) : 2≤run x 263 := by
  by_cases a : 2≤run x 263
  · exact a
  have h := hitCost (at_pos hx 120) v
  have initial := monotone x (show 120+12≤263 by decide)
  rw [plus] at initial
  have c : run (O x 120) 12=1 := by omega
  obtain ⟨k,lt,q⟩ := findStep c
  rw [shift,Nat.add_comm,←shift] at q
  have cut := monotone x (show k+(120+1+131)≤263 by omega)
  rw [plus,plus,last,show 120+1=121 by decide] at cut
  have m := notAlone (at_pos hx k) q u
  omega

/-- No periodicity assumption. Each short segment contains at most
one payment, so every output starting with the 121st is safe. -/
theorem sparseTail (hx : 0<x) (u : NoBreak) (sparse : ∀ i, run (O x i) 132 ≤ 1) :
    VanLandingham.Lychrel 10 (O x 120) ∧ Coded.Lychrel ten (O x 121) := by
  have empty (i : Nat) : tax (O (O x i) 120)=0 := by
    have g := (numbers (at_pos (at_pos hx i) 120)).1
    by_cases h : tax (O (O x i) 120)=0
    · exact h
    have r := notAlone (at_pos hx i) (by omega) u
    have a := Nat.le_trans (monotone (O x i) (show 120+1≤132 by decide)) (sparse i)
    rw [last] at a
    have b := sparse (i+120)
    rw [←shift,run] at b
    change tax (O (O x i) 120)+run (O (O x i) 121) 131 ≤ 1 at b
    omega
  refine clearTail (at_pos hx 120) ?_
  intro i
  apply first_safe (at_pos (at_pos hx 120) i)
  apply allZero
  intro j _
  rw [shift,shift,Nat.add_comm 120,←shift]
  exact empty _

end DecimalRead.Deficit
