import ScaleColumns

/-!
Disjoint parts of a growing word.  An outer pair of blocks keeps a fixed
width on each side. An isolated central block takes each extra position as
a leading zero. The numerical equations let us separate the parts by an
arbitrary number of further zeros.
-/
namespace ScaleDigits

inductive Beat where
  | quiet | land | gain
deriving DecidableEq

def Beat.up : Beat → Nat
  | .gain => 1
  | _ => 0

/-- A positive span specifies the two outer blocks. Span zero is the interior.
Only the interior can fail the palindrome test at the designated landing. -/
structure Part where
  span : Nat
  pal : Bool

def edge (a : Nat) : Part := ⟨a,true⟩
def tile (p : Bool) : Part := ⟨0,p⟩

abbrev Row := List Nat

def legal (b : Nat) (u : Row) := ∀ d ∈ u, d < b
def positive (u : Row) := 0 < u.head?.getD 0
def reflect (u : Row) := u = u.reverse

def Outer (b a : Nat) (e : Beat) (u v : Row) : Prop :=
  ∃ h r j s : Row, u = h ++ r ∧ v = j ++ s ∧
    h.length = a ∧ r.length = a ∧ j.length = a ∧ s.length = a ∧
    positive v ∧ (e = .gain → positive v.reverse) ∧
    number b h + readLow b r = number b j * b^e.up ∧
    number b r + readLow b h = number b s

def Inner (b : Nat) (e : Beat) (u v : Row) : Prop :=
  v.length = u.length + e.up ∧ number b u + readLow b u = number b v

structure Move (b : Nat) (p : Part) (e : Beat) (u v : Row) : Prop where
  valid : legal b v
  turn : if p.span = 0 then Inner b e u v else Outer b p.span e u v
  landing : e = .land → (reflect v ↔ p.pal = true)
  other : 0 < p.span → e ≠ .land → ¬reflect v

inductive Line (b : Nat) (p : Part) : Row → List Beat → Row → Prop where
  | nil (u) : Line b p u [] u
  | cons {u v z : Row} {e es} (head : Move b p e u v) (tail : Line b p v es z) :
      Line b p u (e :: es) z

variable {b a i j : Nat} {B : Digit} {x y z : Tape} {p : Part} {e : Beat}
  {u v w : Row} {es fs : List Beat}

theorem Line.join (f : Line b p u es v) (g : Line b p v fs w) :
    Line b p u (es ++ fs) w := by
  induction f with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

def zeroD : Digit := ⟨0,0,0⟩

def starts : Tape → Bool
  | [] => false
  | d :: _ => 0 < d.a

def finish (B : Digit) (p : Part) (e : Beat) (y : Tape) : Bool :=
  y.all (·.less B) &&
  if e = .land then fits p.pal y else p.span == 0 || different y y.reverse

def innerStep (B : Digit) (e : Beat) (x : Tape) : Option Tape :=
  match columns B x.reverse x 0 with
  | none => none
  | some y =>
    if y.length = x.length then some (List.replicate e.up zeroD ++ y.reverse)
    else none

def outerStep (B : Digit) (a : Nat) (e : Beat) (x : Tape) : Option Tape :=
  let h := x.take a
  let r := x.drop a
  match columns B h.reverse r 0, columns B r.reverse h 0 with
  | some j, some s =>
    let y := (j.drop e.up).reverse ++ s.reverse
    if h.length = a && r.length = a && (j.drop e.up).length = a && s.length = a &&
       decide (j.take e.up = List.replicate e.up zeroD) && starts y &&
       (decide (e ≠ .gain) || starts y.reverse) then some y else none
  | _,_ => none

def next (B : Digit) (p : Part) (e : Beat) (x : Tape) : Option Tape :=
  match (if p.span = 0 then innerStep B e x else outerStep B p.span e x) with
  | none => none
  | some y => if finish B p e y then some y else none

theorem validTape (eq : B.atUV i j = b) (h : x.all (·.less B)) :
    legal b (showAt x i j) := by
  intro d m
  obtain ⟨f,fm,rfl⟩ := List.mem_map.mp m
  rw [←eq]
  exact Digit.lt (List.all_eq_true.mp h f fm) i j

theorem startPos (h : starts x) (i j : Nat) : positive (showAt x i j) := by
  cases x with
  | nil => simp [starts] at h
  | cons d x =>
    simp only [starts,decide_eq_true_eq] at h
    simp only [positive,showAt,List.map_cons,List.head?_cons,Option.getD_some,Digit.atUV]
    omega

theorem read_append (b : Nat) (r s : Row) :
    readLow b (r ++ s) = readLow b r + b^r.length * readLow b s := by
  induction r with
  | nil => simp [readLow]
  | cons d r ih =>
    simp only [List.cons_append,List.length_cons,readLow,ih,Nat.pow_succ]
    grind

@[simp] theorem read_zero (b : Nat) (r : Row) :
    readLow b (r ++ [0]) = readLow b r := by simp [read_append,readLow]

@[simp] theorem at_zeroD (i j : Nat) : zeroD.atUV i j = 0 := by simp [zeroD,Digit.atUV]

theorem innerOK (eq : B.atUV i j = b) (h : innerStep B e x = some y) :
    Inner b e (showAt x i j) (showAt y i j) := by
  simp only [innerStep] at h
  split at h
  · contradiction
  · rename_i w hw
    split at h
    · rename_i len
      cases h
      have val := columns_value eq hw
      cases e <;> simp [Inner,showAt,Beat.up,number,len,Nat.add_comm] at val ⊢ <;> exact val
    · contradiction

theorem highZeros (h : x.take e.up = List.replicate e.up zeroD) (b i j : Nat) :
    readLow b (showAt x i j) = readLow b (showAt (x.drop e.up) i j) * b^e.up := by
  have eq := List.take_append_drop e.up x
  rw [h] at eq
  conv => lhs; rw [←eq]
  simp only [showAt,List.map_append,read_append,List.length_map,List.length_replicate]
  cases e <;> simp [Beat.up,readLow,Nat.mul_comm]

theorem outerOK (eq : B.atUV i j = b) (h : outerStep B a e x = some y) :
    Outer b a e (showAt x i j) (showAt y i j) := by
  simp only [outerStep] at h
  split at h
  · rename_i jh js left right
    split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at c
      obtain ⟨⟨⟨⟨⟨⟨w1,w2⟩,w3⟩,w4⟩,drop⟩,pos⟩,last⟩ := c
      refine ⟨showAt (x.take a) i j, showAt (x.drop a) i j,
        showAt (jh.drop e.up).reverse i j, showAt js.reverse i j,
        ?_,?_,?_,?_,?_,?_,startPos pos i j,?_,?_,?_⟩
      · simp [showAt]
      · simp [showAt]
      · simpa [showAt] using w1
      · simpa [showAt] using w2
      · simpa [showAt] using w3
      · simpa [showAt] using w4
      · intro gain
        simpa [showAt] using startPos (last.resolve_left (by simp [gain])) i j
      · have hh := columns_value eq left
        rw [highZeros drop] at hh
        simpa [number,showAt] using hh
      · simpa [number,showAt] using columns_value eq right
    · contradiction
  · contradiction

theorem nextOK (eq : B.atUV i j = b) (h : next B p e x = some y) :
    Move b p e (showAt x i j) (showAt y i j) := by
  simp only [next] at h
  split at h
  · contradiction
  · rename_i w hw
    split at h
    · rename_i fin
      cases h
      simp only [finish,Bool.and_eq_true] at fin
      refine ⟨validTape eq fin.1,?_,?_,?_⟩
      · split at hw <;> rename_i mode <;> simp only [mode,ite_true,ite_false]
        · exact innerOK eq hw
        · exact outerOK eq hw
      · intro land
        exact shape (by simpa only [land,ite_true] using fin.2) i j
      · intro pos ne
        have dif : different y y.reverse := by
          simpa [ne,Nat.ne_of_gt pos] using fin.2
        simpa [reflect,showAt] using apart dif i j
    · contradiction

end ScaleDigits
