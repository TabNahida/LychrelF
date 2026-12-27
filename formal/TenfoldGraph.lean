import ShiftMersenne

/-! In decimal, a trajectory can visit ten times its starting value
only at step 1 or 2. Check all possible delays through the outer
column bound. For a fixed delay enumerate all legal cut transitions. -/
namespace Tenfold
open Shift Middle PowerRoots
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {r x y a f c d m : Nat} {s t : Cut} {u v : List Nat}

theorem ten : 1 < (10:Nat) := by decide

def Arc (r : Nat) (s t : Cut) :=
  s.h < 10 ∧ t.l < 10 ∧ ∃ y, Pre 10 (2^r) (s.h+t.l) y s.a s.f t.a t.f ∧
    Col 10 y s.u s.v t.u t.v t.h s.l

inductive Path (r : Nat) : Cut → List Nat → List Nat → Prop where
  | stop : Path r E [] []
  | go {s t : Cut} {x y : List Nat} : Arc r s t → Path r t x y → Path r s (s.h::x) (t.l::y)

theorem bound (z : Schedule ten x r) : r≤3 := by
  have q := (firstPair z).1
  rw [Nat.mul_add,Nat.mul_one] at q
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^r < 2^4 by omega)
  omega

theorem start (z : Schedule ten x r) :
    Path r A ((Coded.digits ten x).reverse.map Fin.val) ((Coded.digits ten x).map Fin.val) := by
  have follow (n j : Nat) (e : j+n=width ten x) :
      Path r (here ten x r j) (((Coded.digits ten x).reverse.drop j).map Fin.val)
        (((Coded.digits ten x).drop j).map Fin.val) := by
    induction n generalizing j with
    | zero =>
      rw [Nat.add_zero] at e
      rw [e,List.drop_eq_nil_of_le (by simp [width]),List.drop_eq_nil_of_le (by simp [width]),
          rightEnd z]
      exact .stop
    | succ n ih =>
      have ok : j<width ten x := by omega
      have step : Arc r (here ten x r j) (here ten x r (j+1)) := by
        simp only [Arc,here,lowMore ten z.pos]
        exact ⟨small ten _ _,small ten _ _,_,history z ok (Nat.le_refl r),lastColumn z ok⟩
      rw [dropOne _ (by simpa [width] using ok),dropOne _ ok]
      have q := Path.go step (ih (j+1) (by omega))
      rw [show (here ten x r (j+1)).l=low ten x j from lowMore ten z.pos _] at q
      exact q
  simpa only [List.drop_zero,leftEnd z] using follow (width ten x) 0 (by omega)

/-- Try a high carry code. The low carries and next sums are forced. -/
def process : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, x, _, _, _ => some (x,0)
  | k+1, x, a, f, c => do
    let (y,d) ← process k x (a/2) (f/2) (c/2)
    let h := y+c%2
    let l := y+f%2
    if h/10=a%2 then some (h%10+l%10,2*d+l/10) else none

theorem processOK (z : Pre 10 m x y a f c d) (sz : m=2^r) :
    process r x a f c = some (y,d) := by
  induction z generalizing r with
  | beginAt =>
    cases r with
    | zero => rfl
    | succ r => rw [Nat.pow_succ] at sz; have := Nat.two_pow_pos r; omega
  | @more m x s a f c d i j k l u v prev col ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ] at sz
      unfold Col at col
      rw [process,show (2*a+i)/2=a by omega,show (2*f+j)/2=f by omega,
        show (2*c+k)/2=c by omega,ih (by omega),show (2*a+i)%2=i by omega,
        show (2*f+j)%2=j by omega,show (2*c+k)%2=k by omega]
      have e : (s+k)/10=i := by omega
      simp [e]
      omega

def out (r : Nat) (s : Cut) (l c u : Nat) : Option Cut := do
  let (y,d) ← process r (s.h+l) s.a s.f c
  let h := y+u
  let lo := y+s.v
  if h/10=s.u ∧ lo%10=s.l then some ⟨h%10,l,c,d,u,lo/10⟩ else none

def arcs (r : Nat) (s : Cut) : List Cut :=
  (List.range 10).flatMap fun l =>
    (List.range (2^r)).flatMap fun c =>
      [0,1].filterMap fun u => out r s l c u

theorem Arc.member (z : Arc r s t) : t ∈ arcs r s := by
  obtain ⟨_,lt,y,p,w⟩ := z
  have lim := p.bounds
  unfold Col at w
  refine List.mem_flatMap.mpr ⟨t.l,List.mem_range.mpr lt,
    List.mem_flatMap.mpr ⟨t.a,List.mem_range.mpr lim.2.2.1,?_⟩⟩
  refine List.mem_filterMap.mpr ⟨t.u,by simp; omega,?_⟩
  rw [out,processOK p rfl]
  have u : (y+t.u)/10=s.u := by omega
  have v : (y+s.v)%10=s.l := by omega
  have h : (y+t.u)%10=t.h := by omega
  have d : (y+s.v)/10=t.v := by omega
  simp [u,v,h,d]

def viable (r : Nat) : Nat → Cut → Bool
  | 0, _ => true
  | k+1, s => s == E || (arcs r s).any (viable r k)

theorem possible (w : Path r s u v) (k : Nat) : viable r k s=true := by
  induction w generalizing k with
  | stop => cases k <;> simp [viable]
  | go h _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [viable,Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨_,h.member,ih k⟩)

def live (r : Nat) (s : Cut) := (arcs r s).filter (viable r 4)

theorem peel (w : Path r s u v) (diff : s≠E) :
    ∃ t x y, t∈live r s ∧ u=s.h::x ∧ v=t.l::y ∧ Path r t x y := by
  cases w with
  | stop => exact False.elim (diff rfl)
  | go e q => exact ⟨_,_,_,List.mem_filter.mpr ⟨e.member,possible q _⟩,rfl,rfl,q⟩

theorem exclude (z : Schedule ten x r) : r=0 ∨ r=1 := by
  have sh := bound z
  have h := possible (start z) 4
  by_cases l : r=2
  · subst r
    exact False.elim ((by decide +kernel : viable 2 4 A ≠ true) h)
  by_cases l' : r=3
  · subst r
    exact False.elim ((by decide +kernel : viable 3 4 A ≠ true) h)
  omega

end Tenfold
