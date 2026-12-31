import DeficitRank

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem periodicTax (hx : 0<x) (r : Repeats G x 0 p) : Repeats tax x 0 p := by
  have a := (same_period hx).mp r
  intro i h
  have b := a (i+1) (by omega)
  rw [show i+1+p=i+p+1 by omega] at b
  change A (T (O x i)) = A (T (O x (i+p))) at b
  unfold tax
  rw [a i h,r i h,b]

theorem rotate (hx : 0<x) (r : Repeats G x 0 p) (i : Nat) : run (O x i) p = run x p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := last (O x i) p
    rw [run,shift,← periodicTax hx r i (by omega),ih] at h
    change run (T (O x i)) p = _
    omega

theorem after (r : Repeats G x 0 p) (i : Nat) : Repeats G (O x i) 0 p := by
  intro t _
  rw [shift,shift,← Nat.add_assoc]
  exact r _ (by omega)

/-- The period's deficit does not depend on its phase. -/
theorem count (hx : 0<x) (r : Repeats G x 0 p) :
    2*W (O x p) + run x p = 2*W x + p := by
  have a := (same_period hx).mp r 0 (by decide)
  rw [Nat.zero_add] at a
  change A x = A (O x p) at a
  have h := balance hx p
  rw [a] at h
  omega

theorem isolated (hx : 0<x) (c : tax x=1) (r : run x 13=1) :
    A x=4 ∧ A (T x)=8 := by
  change tax x + run (T x) 12 = 1 at r
  have t := twelve (pos hx) (by omega : run (T x) 12 = 0)
  have u := (numbers hx).2.2
  omega

theorem departure (hx : 0<x) (hp : 13≤p) (u : run x p=1) :
    tax x=0 ∨ (A x=4 ∧ A (T x)=8) := by
  by_cases e : tax x=0
  · exact Or.inl e
  have z := (numbers hx).1
  have a := monotone x hp
  have h := monotone x (show 1≤13 by omega)
  change tax x + 0 ≤ _ at h
  exact Or.inr (isolated hx (by omega) (by omega))

theorem findStep (e : run x p=1) : ∃ i, i<p ∧ tax (O x i)=1 := by
  induction p with
  | zero => simp [run] at e
  | succ p ih =>
    rw [last] at e
    by_cases h : run x p = 1
    · obtain ⟨i,hi,t⟩ := ih h
      exact ⟨i,by omega,t⟩
    exact ⟨p,by omega,by omega⟩

def trapped (a : Nat) := a == 1 || a == 9 || a == 10 || a == 18
def inside (a : Nat) :=
  a == 4 || a == 6 || a == 7 || a == 8 || a == 13 || a == 15 || a == 16 || a == 17

def test (a u : Nat) :=
  let b := one a u
  let g := up a u
  let z := payment a b g
  let bit := a / 10
  (z != 0 && !(a == 4 && b == 8)) ||
    ((!trapped a || (trapped b && z == 0)) &&
      (!inside a || trapped b ||
        (inside b && g == bit && ((z == 1 && g == 0 && b/10 == 0) ||
          (z == 0 && g+b/10 == 1)))))

theorem tested : each 18 (fun a => each 2 (test (a+1)))=true := by decide +kernel

theorem move (hx : 0<x) (h : tax x=0 ∨ (A x=4 ∧ A (T x)=8)) :
    (trapped (A x)=true → trapped (A (T x))=true ∧ tax x=0) ∧
    (inside (A x)=true → trapped (A (T x))=false →
     inside (A (T x))=true ∧ G x=A x/10 ∧
      ((tax x=1 ∧ G x=0 ∧ A (T x)/10=0) ∨ (tax x=0 ∧ G x+A (T x)/10=1))) := by
  have a := extract (eachA (f:=fun a => each 2 (test a)) tested hx) (hiBound x 1)
  have e : test (A x) (upper ten x 1) = true := a
  unfold test at e
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at e
  have r : one (A x) (upper ten x 1) = A (T x) := (stepA hx).symm
  rw [r,←gate hx] at e
  change (payment (A x) (A (T x)) (G x)=0 ∨ _) at h
  unfold tax
  grind

end DecimalRead.Deficit
