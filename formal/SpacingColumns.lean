import TemplateStep

namespace DecimalRead.Template.Spacing
open Guard.Budget (ten highEq lowEq hiBound qBound)
open Middle (pair lower upper)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {x i : Nat} {p : Four} {deep : Bool}

/-- Compute the next pair sum from the old sums at adjacent depths,
the two incoming carries and the leading carry. -/
def cell (a b l h g : Nat) :=
  (b+l)%10 + if g=1 then (a+up b h)%10 else (b+h)%10

theorem cell_eq (hx : 0<x) (i : Nat) :
    pair ten (T x) (i+1) = cell (pair ten x i) (pair ten x (i+1))
      (lower ten x (i+1)) (upper ten x (i+2)) (G x) := by
  have a := highEq x i hx
  have b := highEq x (i+1) hx
  have d := lowEq x (i+1)
  unfold cell up G
  rw [←b.1,←a.2,←b.2,←d.2]
  rcases Middle.bit ten (n:=x) (j:=0) with t|t <;> simp [t,pair,T]

/-- In shallow mode the last two coordinates are unused.
The supplied carry then arrives at depth 5, otherwise at depth 7. -/
structure Columns where
  base : Four
  e : Nat
  f : Nat
  g : Nat

def cols (x : Nat) (deep : Bool) : Columns :=
  ⟨read x, pair ten x 4, if deep then pair ten x 5 else 0, if deep then pair ten x 6 else 0⟩

def next (v : Columns) (deep : Bool) (h : Nat) : Columns :=
  let p := v.base
  let j := up v.g h
  let k := if deep then up v.f j else h
  let m := up v.e k
  let l := up p.d (up p.c (up p.b (p.a/10)))
  let a := up v.e l
  let g := p.bit m
  ⟨move p m, cell p.d v.e l k g,
    if deep then cell v.e v.f a j g else 0, if deep then cell v.f v.g (up v.f a) h g else 0⟩

theorem cols_step (hx : 0<x) (b : Bool) : ∃ h, h<2 ∧ cols (T x) b = next (cols x b) b h := by
  have e : up (pair ten x 4) (upper ten x 5) = upper ten x 4 := (highEq x 4 hx).1.symm
  have f : up (pair ten x 5) (upper ten x 6) = upper ten x 5 := (highEq x 5 hx).1.symm
  have g : up (pair ten x 6) (upper ten x 7) = upper ten x 6 := (highEq x 6 hx).1.symm
  have l : lower ten x 4 =
      up (read x).d (up (read x).c (up (read x).b ((read x).a/10))) := by
    have z : lower ten x 0=0 := rfl
    simp only [(lowEq x 3).1,(lowEq x 2).1,(lowEq x 1).1,(lowEq x 0).1,z,Nat.add_zero]
    rfl
  have a : lower ten x 5 = up (pair ten x 4) (lower ten x 4) := (lowEq x 4).1
  have d : lower ten x 6 = up (pair ten x 5) (lower ten x 5) := (lowEq x 5).1
  have v := actual hx
  cases b
  · refine ⟨_,hiBound x 5,?_⟩
    simp only [cols,next,Bool.false_eq_true,↓reduceIte,e,←l,←v.1,←v.2,cell_eq hx 3]
    rfl
  · refine ⟨_,hiBound x 7,?_⟩
    simp only [cols,next,↓reduceIte,g,f,e,←l,←a,←d,←v.1,←v.2,
      cell_eq hx 3,cell_eq hx 4,cell_eq hx 5]
    rfl

def follows (x : Nat) : List Four → Prop
  | [] => True
  | y::ys => read (T x) = y ∧ follows (T x) ys

def blocked (v : Columns) (b : Bool) : List Four → Bool
  | [] => false
  | y::ys => each 2 fun h =>
    let u := next v b h
    !decide (u.base = y) || blocked u b ys

theorem impossible {ys : List Four} (hx : 0<x) (p : follows x ys)
    (r : blocked (cols x deep) deep ys = true) : False := by
  induction ys generalizing x with
  | nil => cases r
  | cons y ys ih =>
    obtain ⟨h,a,z⟩ := cols_step hx deep
    rw [blocked] at r
    have k := extract r a
    rw [←z] at k
    rw [follows] at p
    simp only [cols,p.1,decide_true,Bool.not_true,Bool.false_or] at k
    rw [←p.1] at k
    exact ih (pos hx) p.2 k

end DecimalRead.Template.Spacing
