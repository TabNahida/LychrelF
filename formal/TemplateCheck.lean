import TemplateStep

namespace DecimalRead.Template
open Guard.Budget (ten hiBound lowEq qBound)
open Middle (pair low high lower upper)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {x i j t : Nat}

def cycle (i : Nat) :=
  if i < 8 then 8 else if i < 20 then 12 else if i < 27 then 7 else
  if i < 54 then 9 else if i < 87 then 11 else if i < 111 then 12 else 14

def tick (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => advance (tick i n)

def safe (i : Nat) : Prop := i < 8 ∨ (36 ≤ i ∧ i < 54)
instance (i) : Decidable (safe i) := by unfold safe; infer_instance

def candidate (i : Nat) : Prop :=
  i = 10 ∨ i = 23 ∨ i = 31 ∨ i = 54 ∨ i = 57 ∨ i = 77 ∨
  i = 83 ∨ i = 95 ∨ i = 107 ∨ i = 111 ∨ i = 119
instance (i) : Decidable (candidate i) := by unfold candidate; infer_instance

def aligned (p q : Four) : Prop :=
  q.a = 2*(p.a%10) ∧ q.b = 2*((p.b+p.a/10)%10) ∧
  q.c = 2*((p.c+(p.b+p.a/10)/10)%10) ∧
  q.d = 2*((p.d+(p.c+(p.b+p.a/10)/10)/10)%10)
instance (p q) : Decidable (aligned p q) := by unfold aligned; infer_instance

def test (i d : Nat) :=
  let p := row i d
  locate p == i && each 2 fun h =>
    let q := move p h
    decide (locate q < 125 → locate q = advance i ∧ p.bit h = gainBit i ∧
      (aligned p q → candidate i)) &&
    each 2 fun j => decide (locate (move q j) < 125 → locate q < 125)

def verify (i : Nat) :=
  advance i < 125 && tick i (cycle i) == i &&
    decide (safe i → safe (advance i) ∧ ¬ candidate i) &&
    each (if i < 8 then 19 else 1) (test i)

theorem checked : each 125 verify = true := by decide +kernel

theorem facts (h : i<125) :
    advance i < 125 ∧ tick i (cycle i) = i ∧ (safe i → safe (advance i) ∧ ¬ candidate i) ∧
    each (if i<8 then 19 else 1) (test i) = true := by
  have q := extract checked h
  simpa only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using q

theorem tests (hs : idAt x < 125) :
    let p := read x
    each 2 (fun h =>
      let q := move p h
      decide (locate q < 125 → locate q = advance (idAt x) ∧ p.bit h = gainBit (idAt x) ∧
        (aligned p q → candidate (idAt x))) &&
      each 2 fun j => decide (locate (move q j) < 125 → locate q < 125)) = true := by
  let d := if idAt x < 8 then (read x).d else 0
  have b : d < if idAt x < 8 then 19 else 1 := by
    unfold d; split
    · exact qBound x 3
    decide
  have e : read x = row (idAt x) d := by
    by_cases h : idAt x < 8
    · simpa only [d,h,↓reduceIte] using matched hs
    simpa only [d,row,h,↓reduceIte] using matched hs
  have q := extract (facts hs).2.2.2 b
  simp only [test,Bool.and_eq_true,←e] at q
  exact q.2

theorem align (pal : T x = Ordinary.rev 10 (T x)) : aligned (read x) (read (T x)) := by
  have a (j : Nat) : pair ten (T x) j = 2*((pair ten x j + lower ten x j)%10) := by
    have h : high ten (T x) j=low ten (T x) j :=
      congrArg (fun w => Middle.atPos w j) ((Ordinary.palindrome ten _).mp pal).symm
    rw [← (lowEq x j).2]
    unfold pair
    rw [h,Nat.two_mul]
  have z : lower ten x 0 = 0 := rfl
  simp only [aligned,read,A,B,C,a,(lowEq x 2).1,(lowEq x 1).1,(lowEq x 0).1,z,Nat.add_zero,
    and_self]

theorem single (hx : 0<x) (a : idAt x < 125) (b : idAt (T x) < 125) :
    idAt (T x) = advance (idAt x) ∧ G x = gainBit (idAt x) ∧
      (T x = Ordinary.rev 10 (T x) → candidate (idAt x)) := by
  have m := extract (tests a) (hiBound x 4)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at m
  have z := m.1
  have u := actual hx
  rw [←u.1,←u.2] at z
  have h := z b
  exact ⟨h.1,h.2.1,fun pal => h.2.2 (align pal)⟩

/-- The intermediate label cannot be lost if the two samples are in the table. -/
theorem bridge (hx : 0<x) (a : idAt x < 125) (c : idAt (T (T x)) < 125) :
    idAt (T x) < 125 := by
  have m := extract (tests a) (hiBound x 4)
  simp only [Bool.and_eq_true] at m
  have z := of_decide_eq_true (extract m.2 (hiBound (T x) 4))
  rw [←(actual hx).1,←(actual (pos hx)).1] at z
  exact z c

theorem jump (hx : 0<x) (a : idAt x < 125) (c : idAt (T (T x)) < 125) :
    idAt (T x) = advance (idAt x) ∧ idAt (T (T x)) = tick (idAt x) 2 := by
  have b := bridge hx a c
  have k := (single hx a b).1
  rw [(single (pos hx) b c).1,k]
  exact ⟨rfl,rfl⟩

theorem sharp :
    idAt 12001191 = 9 ∧ idAt (O 12001191 1) = 125 ∧ idAt (O 12001191 2) = 125 ∧
    idAt (O 12001191 3) = 8 ∧ tick 9 3 = 12 ∧ O 12001191 3 = 104644650 := by
  decide +kernel

end DecimalRead.Template
