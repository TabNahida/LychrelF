import DeficitFar

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 56000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- LSB first, including the twelve steps before the first payment
and ending with the second payment. -/
def ends : List (Nat × Nat) :=
  [(2,3413),
   (2,3669),
   (4,36181),
   (4,36437),
   (5,43690),
   (5,76458),
   (6,167253),
   (6,167509),
   (7,338602),
   (7,346794),
   (9,1395370),
   (11,5589674)]

def due (d i : Nat) : Nat := if i=12 ∨ i=d+12 then 1 else 0

def word (x : Nat) : Nat → Nat → Nat → Nat
  | 0,_,z => z
  | n+1,i,z => word (T x) n (i+1) (z+G x*2^i)

def inspect (d : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,a,z => a != 8 || ends.contains (d,z)
  | n+1,i,a,z =>
    let go := fun r =>
      let b := one a r
      let g := up a r
      payment a b g != due d i || inspect d n (i+1) b (z+g*2^i)
    go 0 && (a≥10 || go 1)

def review (d a : Nat) := inspect d (d+13) 0 a 0

theorem checkEnds :
    each 12 (fun i => review (i+1) 8 && review (i+1) 17) = true := by decide +kernel

theorem smallCarry (hx : 0<x) :
    ∃ r, r<2 ∧ (10≤A x → r=0) ∧ A (T x)=one (A x) r ∧ G x=up (A x) r := by
  by_cases h : 10≤A x
  · refine ⟨0,by decide,fun _ => rfl,?_⟩
    have y := qBound x 0
    change A x<19 at y
    have b := hiBound x 1
    rw [stepA hx,gate hx]
    unfold one top up
    have eq : (A x+upper ten x 1)/10=1 := by omega
    have c : (A x+0)/10=1 := by omega
    simp only [eq,c,↓reduceIte,and_self]
  exact ⟨_,hiBound x 1,fun u => False.elim (h u),stepA hx,gate hx⟩

theorem soundEnds (hx : 0<x)
    (a : inspect d n i (A x) z=true) (b : A (O x n)=8)
    (pay : ∀ j, j<n → tax (O x j)=due d (i+j)) :
    ends.contains (d,word x n i z)=true := by
  induction n generalizing x i z with
  | zero =>
    change A x=8 at b
    simpa [inspect,b,word] using a
  | succ n ih =>
    obtain ⟨r,lt,h,face,g⟩ := smallCarry hx
    have c : payment (A x) (one (A x) r) (up (A x) r)=due d i := by
      rw [←face,←g]
      exact pay 0 (by omega)
    rw [word]
    apply ih (pos hx)
    · rw [face,g]
      rcases show r=0 ∨ r=1 by omega with e|e
      · subst r
        rw [inspect,Bool.and_eq_true] at a
        simpa [c] using a.1
      · subst r
        have lt : A x<10 := by omega
        rw [inspect,Bool.and_eq_true] at a
        simpa [c,show ¬ A x≥10 by omega] using a.2
    · rwa [along]
    · intro j hj
      rw [along,show i+1+j=i+(j+1) by omega]
      exact pay _ (by omega)

end DecimalRead.Deficit
