import DecimalLifts

/-!
The length of the cover comes from a four-component dot product.
This connects the word computation to the Fibonacci bounds.
-/
namespace DecimalAncestor
open Coded ImagePairs
set_option maxHeartbeats 1000000

def dot (p : Four) (v : Cut → List W) :=
  p.a*(v .a).length + p.b*(v .b).length +
  p.c*(v .c).length + p.d*(v .d).length

def bit (q : Nat) := if q%2=0 then false else true
def clock (qs : List Nat) := qs.map bit

theorem shift (s : Four) (v : Cut → List W) (q : Nat) :
    dot s (branch v q) = dot (s.turn (bit q)) v := by
  by_cases e : q%2 = 0
  · simp [dot,branch,bit,e,sides,Cut.flip,Four.turn]
    omega
  · simp [dot,branch,bit,e,bonus,sides,Cut.move,Four.turn,Nat.mul_add,Nat.add_mul]
    omega

theorem transfer (z : Option D) (qs : List Nat) (s : Four) :
    dot s (cover z qs) = dot ((clock qs).foldl Four.turn s) (cover z []) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    change dot s (fun t => cover z (q::qs) t) = _
    simp only [cover,clock,List.map_cons,List.foldl_cons]
    exact (shift s _ q).trans (ih _)

def finish (z : Option D) (s : Four) :=
  match z with
  | none => s.equal
  | some x => if x.val%2 = 0 then s.fromZero else s.fromOne

theorem size (z : Option D) (qs : List Nat) :
    (cover z qs .a).length = finish z (score (clock qs)) := by
  have a : (cover z qs .a).length = dot start (cover z qs) := by simp [dot,start]
  rw [a,transfer]
  unfold score
  generalize List.foldl Four.turn start (clock qs) = s
  cases z with
  | none => simp [dot,cover,accepts,Cut.hi,Cut.lo,finish,Four.equal]
  | some x =>
    by_cases h : x.val%2 = 0
    · simp [dot,cover,accepts,Cut.lo,finish,Four.fromZero,h]
    · have r : x.val%2 = 1 := by omega
      simp [dot,cover,accepts,Cut.lo,finish,Four.fromOne,r]

def limit (z : Option D) (n : Nat) :=
  match z with
  | none => boundEven n
  | some _ => boundOdd n

theorem bound (z : Option D) (qs : List Nat) :
    (cover z qs .a).length ≤ limit z qs.length := by
  rw [size]
  have h : (clock qs).length = qs.length := by simp [clock]
  cases z with
  | none => simpa [h,finish,limit] using even (clock qs)
  | some x =>
    have a := DecimalAncestor.odd (clock qs)
    rw [h] at a
    simp only [limit,finish]
    split <;> omega

def Reached (y : W) := ∃ x : W, 0 < lead x ∧ x.length = y.length ∧ mirrorSum x = value y

theorem arrive {y : W} (h : Reached y) : Arrives .a y := by
  obtain ⟨x,_,len,eq⟩ := h
  exact ⟨x,len,by simp [Cut.hi,Cut.lo,eq]⟩

theorem widthPreserving {z : Option D} {qs : List Nat} {ys : List W}
    (nd : ys.Nodup) (valid : ∀ y ∈ ys, Profile z qs y ∧ Reached y) :
    ys.length ≤ limit z qs.length := by
  have incl : ys ⊆ cover z qs .a := by
    intro y p
    exact complete (valid y p).1 (arrive (valid y p).2)
  exact Nat.le_trans (nd.length_le_of_subset incl) (bound z qs)

#print axioms widthPreserving
end DecimalAncestor
