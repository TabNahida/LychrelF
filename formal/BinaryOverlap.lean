import TwoWidths
import PalEntrance

/-!
Binary outputs with parents of both widths.  The finite exclusion uses one
bit per possible output and checks every positive-time palindrome directly.
-/
namespace BinaryOverlap
open Coded Ordinary PowerBases PowerAncestors RunCertificate PalEntrance
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev hb : 1 < 2 := by decide

def parents (d y : Nat) : Prop :=
  width 2 y = d ∧
  (∃ x, 0 < x ∧ width 2 x = d ∧ x + rev 2 x = y) ∧
   ∃ z, 0 < z ∧ width 2 z = d-1 ∧ z + rev 2 z = y

theorem length {w : List Nat} (c : canonical 2 w) :
    width 2 (PowerBases.read 2 w) = w.length := by
  rw [width_eq hb,← List.length_reverse,encoded hb c]
  simp [asWord]

/-- Fill the last k bits of a prefix of value x, reversal r and place weight p. -/
def tree : Nat → Nat → Nat → Nat → Nat
  | 0, x,r,_ => 2^(x+r)
  | k+1, x,r,p => tree k (2*x) r (2*p) ||| tree k (2*x+1) (r+p) (2*p)

theorem present {w : List Nat} (ok : allowed 2 w) (x r p : Nat) :
    (tree w.length x r p).testBit
      (x*2^w.length + PowerBases.read 2 w + (r + p*low 2 w)) = true := by
  induction w generalizing x r p with
  | nil => simp [tree,PowerBases.read,low]
  | cons a w ih =>
    have bit := ok a (by simp)
    have tail : allowed 2 w := fun _ h => ok _ (List.mem_cons_of_mem _ h)
    rw [List.length_cons,tree,Nat.testBit_or,Bool.or_eq_true,PowerBases.read,low,Nat.pow_succ]
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · left
      refine Eq.trans ?_ (ih tail (2*x) r (2*p))
      congr 1
      grind -verbose
    · right
      refine Eq.trans ?_ (ih tail (2*x+1) (r+p) (2*p))
      congr 1
      grind -verbose

def images : Nat → Nat
  | 0 => 0
  | n+1 => tree n 1 1 2

theorem found {x : Nat} (pos : 0 < x) :
    (images (width 2 x)).testBit (x+rev 2 x) = true := by
  obtain ⟨w,c,e,t⟩ := word_of hb pos
  rw [t,e,length c]
  cases w with
  | nil => simp [canonical] at c
  | cons a w =>
    have one : a = 1 := by
      have hi := c.1 a (by simp)
      have lo : 0 < a := c.2
      omega
    subst a
    have tail : allowed 2 w := fun _ h => c.1 _ (List.mem_cons_of_mem _ h)
    simpa [images,PowerBases.read,low] using present tail 1 1 2

abbrev Entry := Nat × List Nat

def table : Nat → List Entry
  | 4 => [(0b1001,[4,5,5])]
  | 6 => [(0b101101,[])]
  | 7 => [(0b1010001,[7,8,8])]
  | 8 => [(0b10111101,[]),(0b10011001,[8,9,9,10,11,12,13,14,14,15,15])]
  | 9 => [(0b101100101,[9,10,10,11,12]),(0b100101001,[9,10,10])]
  | 10 => [(0b1010010001,[]),(0b1011111101,[]),(0b1010110101,[]),(0b1001001001,[10,11,11])]
  | 11 => [(0b10100011001,[11,12,13,14,14,15,15,16,16]),
           (0b10111001101,[11,12,13,14,14,15,15]),
           (0b10101010101,[11,12,12]),(0b10010001001,[11,12,12])]
  | _ => []

def bits : List Entry → Nat
  | [] => 0
  | (y,_)::xs => 2^y ||| bits xs

theorem recorded {y : Nat} (xs : List Entry) (h : (bits xs).testBit y = true) :
    ∃ ws, (y,ws) ∈ xs := by
  induction xs with
  | nil => simp [bits] at h
  | cons p xs ih =>
    rcases p with ⟨z,ws⟩
    simp only [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with rfl|h
    · exact ⟨ws,by simp⟩
    obtain ⟨us,ok⟩ := ih h
    exact ⟨us,List.mem_cons_of_mem _ ok⟩

def returns (x : Nat) : List Nat → Bool
  | [] => false
  | w::ws =>
    let r := fixedReverse 2 4 w x
    sized 2 4 w x && (if ws.isEmpty then x == r else returns (x+r) ws)

theorem hit {ws : List Nat} {x : Nat} (h : returns x ws = true) :
    ∃ t, t+1 = ws.length ∧ orbit 2 x t = rev 2 (orbit 2 x t) := by
  induction ws generalizing x with
  | nil => simp [returns] at h
  | cons w ws ih =>
    rw [returns,Bool.and_eq_true] at h
    have r := (sized_ok hb h.1).2.2
    cases ws with
    | nil => exact ⟨0,rfl,(beq_iff_eq.mp h.2).trans r.symm⟩
    | cons u us =>
      obtain ⟨t,e,p⟩ := ih h.2
      exact ⟨t+1,by simp at e ⊢; omega,by rw [VanLandingham.shift,r]; exact p⟩

def test (d y : Nat) (ws : List Nat) : Bool :=
  (decide (1 < ws.length) && returns y ws) ||
  (decide (d = 6 ∨ d = 8 ∨ d = 10) &&
    ((sized 2 4 d y && (y == fixedReverse 2 4 d y)) ||
      decide (d = 10 ∧ y = 0b1010010001)))

def audit (d : Nat) : Bool :=
  ((images d &&& images (d-1)) == bits (table d)) &&
  (table d).all (fun p => test d p.1 p.2)

theorem checked : (List.range 12).all audit = true := by decide +kernel

theorem small {d y : Nat} (bound : d < 12) (two : parents d y)
    (ok : VanLandingham.Lychrel 2 y) :
    (d = 6 ∨ d = 8 ∨ d = 10) ∧ (y = rev 2 y ∨ (d = 10 ∧ y = 0b1010010001)) := by
  obtain ⟨_,⟨x,hx,dx,ex⟩,⟨z,hz,dz,ez⟩⟩ := two
  have a := found hx
  have b := found hz
  rw [dx,ex] at a
  rw [dz,ez] at b
  have proof := List.all_eq_true.mp checked d (List.mem_range.mpr bound)
  simp only [audit,Bool.and_eq_true,beq_iff_eq] at proof
  have here : (bits (table d)).testBit y = true := by
    rw [← proof.1,Nat.testBit_and,a,b]; rfl
  obtain ⟨ws,e⟩ := recorded _ here
  have row := List.all_eq_true.mp proof.2 (y,ws) e
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at row
  rcases row with ⟨wide,steps⟩|⟨d0,p⟩
  · obtain ⟨t,sz,eq⟩ := hit steps
    exact (ok.2 t (by omega) eq).elim
  · refine ⟨d0,?_⟩
    rcases p with ⟨sz,p⟩|p
    · exact Or.inl (p.trans (sized_ok hb sz).2.2.symm)
    · exact Or.inr p

#print axioms BinaryOverlap.small
end BinaryOverlap
