import GaugeColumns
import TemplateTable

namespace DecimalRead.Template
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {x y k i j n u h : Nat}

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def read (x : Nat) : Four := ⟨A x, B x, C x, pair ten x 3⟩

def Four.value (p : Four) := ((p.a*19+p.b)*19+p.c)*19+p.d

def row (i d : Nat) : Four :=
  let w := letter i
  ⟨w/6859, w/361%19, w/19%19, if i<8 then d else w%19⟩

/-- The first eight labels read three sums. The other 117 read four.
The hash only suggests a name. Check all the digits before accepting. -/
def locate (p : Four) :=
  let w := p.value
  let i := hint ((w/128 + offset (w%128))%512)
  if i<125 ∧ p = row i p.d then i else 125

def idAt (x : Nat) := locate (read x)

theorem matched (h : idAt x < 125) : read x = row (idAt x) (read x).d := by
  unfold idAt locate at *
  dsimp only at *
  split at h <;> rename_i a
  · rw [ite_eq_left a]; exact a.2
  omega

def Four.bit (p : Four) (h : Nat) := up p.a (up p.b (up p.c (up p.d h)))

def four (a b c d h : Nat) :=
  (d+(c+(b+a/10)/10)/10)%10 +
    if up a (up b (up c (up d h))) = 1 then (c+up d h)%10 else (d+h)%10

def move (p : Four) (h : Nat) : Four :=
  let j := up p.d h
  let k := up p.c j
  ⟨one p.a (up p.b k), two p.a p.b k, three p.a p.b p.c j, four p.a p.b p.c p.d h⟩

theorem stepD (hx : 0<x) : pair ten (T x) 3 =
    four (A x) (B x) (C x) (pair ten x 3) (upper ten x 4) := by
  have a := highEq x 0 hx
  have b := highEq x 1 hx
  have c := highEq x 2 hx
  have d := highEq x 3 hx
  have e := lowEq x 0
  have f := lowEq x 1
  have g := lowEq x 2
  have h := lowEq x 3
  have z : lower ten x 0 = 0 := rfl
  simp only [z,Nat.add_zero] at e
  rw [e.1] at f
  rw [f.1] at g
  rw [g.1] at h
  unfold four A B C up
  simp only [←d.1,←c.1,←b.1,←a.1,←h.2,←c.2,←d.2]
  rcases Middle.bit ten (n:=x) (j:=0) with t|t <;> simp [t,pair,T]

theorem actual (hx : 0<x) :
    read (T x) = move (read x) (upper ten x 4) ∧
    G x = (read x).bit (upper ten x 4) := by
  have a : up (A x) (upper ten x 1) = G x := (highEq x 0 hx).1.symm
  have b : up (B x) (upper ten x 2) = upper ten x 1 := (highEq x 1 hx).1.symm
  have c : up (C x) (upper ten x 3) = upper ten x 2 := (highEq x 2 hx).1.symm
  have d : up (pair ten x 3) (upper ten x 4) = upper ten x 3 := (highEq x 3 hx).1.symm
  constructor
  · simp only [read,move,stepA hx,stepB hx,stepC hx,stepD hx,d,c,b]
  simp only [read,Four.bit,d,c,b,a]

/-- When the input and successor sums agree, all literal output pairs agree. -/
def same (x y k : Nat) := ∀ j, j<k → pair ten x j = pair ten y j

theorem literal (e : same x y k) (f : same (T x) (T y) k) :
    Guard.Same ten (T x) (T y) k := by
  have c (j : Nat) (h : j≤k) : lower ten x j = lower ten y j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [(lowEq x j).1,(lowEq y j).1,ih (by omega),e j h]
  intro j h
  have l : low ten (T x) j = low ten (T y) j := by
    rw [(lowEq x j).2,(lowEq y j).2,c j (by omega),e j h]
  have g := f j h
  unfold pair at g
  exact ⟨l,by omega⟩

end DecimalRead.Template
