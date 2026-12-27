import CodedLychrel

/-!
Affine digit certificates for a whole range of bases.  The two independent
parameters are nonnegative, so a strict constant and weak slope inequalities
certify a strict digit comparison. All words are written high end first.
-/
namespace ScaleDigits
open Coded

structure Digit where
  a : Nat
  h : Nat
  v : Nat
deriving DecidableEq

abbrev Tape := List Digit

def Digit.atUV (x : Digit) (i j : Nat) := x.a+x.h*i+x.v*j
def showAt (x : Tape) (i j : Nat) := x.map (·.atUV i j)
def Digit.less (x y : Digit) : Bool := x.a < y.a && x.h ≤ y.h && x.v ≤ y.v

def different : Tape → Tape → Bool
  | d :: u, e :: v => d.less e || different u v
  | _,_ => false

def fits (pal : Bool) (x : Tape) : Bool :=
  if pal then decide (x=x.reverse) else different x x.reverse

def readLow (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x+b*readLow b xs

def number (b : Nat) (x : List Nat) := readLow b x.reverse

variable {b i j n : Nat} {B d e : Digit} {x y z : Tape}

def spell (hb : 1<b) (n : Nat) := (digits hb n).reverse.map Fin.val

theorem byVal (x y : Word b) (h : x.map Fin.val = y.map Fin.val) : x=y := by
  induction x generalizing y with
  | nil => simpa using h.symm
  | cons d x ih =>
    cases y with
    | nil => simp at h
    | cons e y =>
      obtain ⟨a,q⟩ := List.cons.inj h
      rw [show d=e from Fin.ext a, ih y q]

theorem spelled (hb : 1<b) (n : Nat) :
    spell hb n = (spell hb n).reverse ↔ digits hb n = (digits hb n).reverse := by
  simp only [spell, List.map_reverse,List.reverse_reverse]
  constructor
  · intro e
    apply byVal
    rw [List.map_reverse,e]
  · intro e
    exact (List.map_reverse ..).symm.trans (congrArg (List.map Fin.val) e.symm)

theorem Digit.lt (h : d.less e) (i j : Nat) : d.atUV i j < e.atUV i j := by
  simp only [less,Bool.and_eq_true,decide_eq_true_eq] at h
  have := Nat.mul_le_mul_right i h.1.2
  have := Nat.mul_le_mul_right j h.2
  unfold atUV
  omega

theorem apart (h : different x y) (i j : Nat) : showAt x i j ≠ showAt y i j := by
  induction x generalizing y with
  | nil => simp [different] at h
  | cons d x ih =>
    cases y with
    | nil => simp [different] at h
    | cons e y =>
      simp only [different,Bool.or_eq_true] at h
      intro bad
      obtain ⟨same,s⟩ := List.cons.inj bad
      rcases h with a|a
      · exact Nat.ne_of_lt (Digit.lt a i j) same
      · exact ih a s

theorem shape {p : Bool} (h : fits p x) (i j : Nat) :
    showAt x i j = (showAt x i j).reverse ↔ p = true := by
  cases p with
  | false =>
    simp only [fits,Bool.false_eq_true,ite_false] at h
    have a := apart h i j
    simpa [showAt] using a
  | true =>
    simp only [fits,ite_true,decide_eq_true_eq] at h
    simp only [iff_true]
    exact (congrArg (fun z => showAt z i j) h).trans (List.map_reverse ..)

theorem encodeLow (x : Word b) : readLow b (x.map Fin.val) = fromLow x := by
  induction x with
  | nil => rfl
  | cons d x ih => simp only [List.map_cons,readLow,fromLow,ih]

theorem reverseAdd (hb : 1<b) (n : Nat) :
    add hb n = n + readLow b (spell hb n) := by
  rw [add,spell,encodeLow]
  rfl

theorem canonical (hb : 1<b) {u : List Nat} (valid : ∀ d ∈ u, d < b)
    (pos : 0 < u.head?.getD 0) :
    spell hb (number b u) = u ∧ u.length ≤ number b u := by
  let w := u.map (fun d => (⟨d%b,Nat.mod_lt _ (by omega)⟩ : Fin b))
  have dec : w.map Fin.val = u := by
    simp only [w,List.map_map,Function.comp_def]
    exact List.map_congr_left (fun d m => Nat.mod_eq_of_lt (valid d m)) |>.trans (List.map_id _)
  have lead : 0 < Coded.lead w := by
    rw [← dec] at pos
    simpa [Coded.lead] using pos
  have eq : number b u = value w := by
    rw [number,← dec,←List.map_reverse,encodeLow];rfl
  have c := correct hb w lead
  rw [eq,spell,c.2,List.reverse_reverse,dec]
  exact ⟨rfl,by simpa [w] using c.1⟩

end ScaleDigits
