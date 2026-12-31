import TemplateSampling

namespace DecimalRead.Template.Spacing
open Guard.Budget (ten hiBound qBound)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {x i j t n : Nat}

/-- Only two departures can line up all four output pairs.
The first four (respectively three) subsequent observations matter. -/
def trail (i t : Nat) (q : Four) : Bool :=
  match i, t with
  | 45, 1 => decide (q = ⟨8,10,11,0⟩)
  | 45, 2 => decide (q = ⟨17,1,3,1⟩)
  | 45, 3 => decide (q = ⟨8,9,4,4⟩)
  | 45, 4 => decide (q = ⟨16,18,8,8⟩)
  | 50, 1 => decide (q = ⟨15,13,16,6⟩)
  | 50, 2 => decide (q = ⟨6,10,11,13⟩)
  | 50, 3 => decide (q = ⟨13,1,4,8⟩)
  | _, _ => true

def prior (i t j : Nat) (p : Four) :=
  decide ((j = 45 → t = 1 ∧ i = 53) ∧ (j = 50 → t = 1 ∧ i = 49) ∧
    (j = 49 → t = 1 ∧ i = 48) ∧
    (j = 48 → p = ⟨17,1,3,3⟩ ∨ p = ⟨17,1,3,12⟩))

def timeOK (i t : Nat) := decide ((i = 45 ∧ t = 3) ∨ (i = 50 ∧ t = 7))

def event (i t : Nat) (p q : Four) :=
  timeOK i t && decide (p = ⟨8,9,4,4⟩ ∧ q = ⟨16,18,8,8⟩)

def duration (i n : Nat) := decide ((i=45 ∧ n=7) ∨ (i=50 ∧ n=11))

/-- Two carries that produce identical observations need only one check. -/
def branch (p : Four) (f : Four → Nat → Bool) :=
  f (move p 0) (p.bit 0) &&
    ((decide (move p 0 = move p 1) && p.bit 0 == p.bit 1) || f (move p 1) (p.bit 1))

-- Stop at the first return. The three flags record the validity of all
-- predictions, the absence of a match and agreement with the short trail.
def scan (i t : Nat) (p : Four) (ok clear path : Bool) : Nat → Bool
  | 0 => true
  | k+1 => branch p fun q g =>
    let z := locate q
    let a := ok && g == gainBit (tick i t) && (!decide (aligned p q) || event i t p q)
    let b := clear && !decide (aligned p q)
    let c := path && trail i (t+1) q
    if safe z then
      a && z == tick i (t+1) && prior i (t+1) z p && (b || (c && duration i (t+1)))
    else scan i (t+1) q a b c k

def test (i : Nat) :=
  !decide (safe i) ||
  each (if i < 8 then 19 else 1) fun d => scan i 0 (row i d) true true true 12

-- Split the eight wildcard cases to bound peak memory in the kernel.
theorem small0 : test 0 = true := by decide +kernel
theorem small1 : test 1 = true := by decide +kernel
theorem small2 : test 2 = true := by decide +kernel
theorem small3 : test 3 = true := by decide +kernel
theorem small4 : test 4 = true := by decide +kernel
theorem small5 : test 5 = true := by decide +kernel
theorem small6 : test 6 = true := by decide +kernel
theorem small7 : test 7 = true := by decide +kernel

theorem rest : each 125 (fun i => i<8 || test i) = true := by decide +kernel

theorem correct {i : Nat} (h : i<125) : test i = true := by
  have w := extract rest h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at w
  rcases w with l|r
  · have f : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases f with e|e|e|e|e|e|e|e <;> subst i
    · exact small0
    · exact small1
    · exact small2
    · exact small3
    · exact small4
    · exact small5
    · exact small6
    · exact small7
  exact r

end DecimalRead.Template.Spacing
