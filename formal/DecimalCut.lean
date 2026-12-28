import DecimalLocks

/-!
Carry histories at a fixed distance from the ends. The third component of
a growing step is the digit exposed at the cut after the leading shift.
The exceptional set is closed as we move inwards, even without testing
the final equality again. Every state requires a high carry at step five.
-/
namespace DecimalGap
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (next pair upper lower high low)
open DecimalDelay
set_option maxHeartbeats 4000000

def code (g b c h : Nat) := (if g = 1 then 4 + 4*h else 0) + 2*b + c

def tag (x k : Nat) :=
  code (upper ten x 0) (upper ten x k) (lower ten x k) (high ten (next 10 x) k)

def history (x k : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => tag x k :: history (next 10 x) k t

def forkAt (v q b : Nat) :=
  let c := v%2
  let h := if v < 4 then (q+b)%10 else v/4-1
  let w := code (if v < 4 then 0 else 1) b ((q+c)/10) ((q+b)%10)
  (w, h+(q+c)%10)

def children : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | v::vs, q => [0,1].flatMap fun b =>
    if v/2%2 = (q+b)/10 then
      let (w, r) := forkAt v q b
      (children vs r).map (w :: ·)
    else []

theorem tag_bit (x k : Nat) : tag x k /2%2 = upper ten x k := by
  have := hiBound x k
  have := Middle.lo_bit ten x k
  unfold tag code
  split <;> omega

theorem fork_ok {x : Nat} (p : 0 < x) (k : Nat) :
    forkAt (tag x k) (pair ten x k) (upper ten x (k+1)) =
    (tag x (k+1),pair ten (next 10 x) k) := by
  have h := highEq x k p
  have s := lowEq x k
  have i := hiBound x k
  have j := Middle.lo_bit ten x k
  have z : tag x k % 2 = lower ten x k := by unfold tag code; split <;> omega
  unfold forkAt
  simp only [z, ←s.1, ←s.2]
  rcases Middle.bit ten (n:=x) (j:=0) with g|g
  · have v : tag x k < 4 := by unfold tag code; rw [g]; simp; omega
    rw [g] at h
    simp only [v, ↓reduceIte, ←h.2]
    simp only [tag, g, code, pair, Nat.add_zero, Nat.zero_ne_one, ↓reduceIte,
      Nat.add_comm (high ten (next 10 x) k)]
  · have v : ¬ tag x k < 4 := by unfold tag code; rw [g]; simp; omega
    have a : tag x k /4 - 1 = high ten (next 10 x) k := by
      unfold tag code; rw [g]; simp; omega
    rw [g] at h
    simp only [v, ↓reduceIte, ←h.2, a]
    simp only [tag, g, pair, Nat.add_comm (high ten (next 10 x) k)]

theorem moves {x : Nat} (p : 0 < x) (k t : Nat) :
    history x (k+1) t ∈ children (history x k t) (pair ten x k) := by
  induction t generalizing x with
  | zero => simp [history, children]
  | succ t ih =>
    rw [history, history, children, List.mem_flatMap]
    refine ⟨upper ten x (k+1), ?_, ?_⟩
    · simpa using Middle.bit ten (n:=x) (j:=k+1)
    rw [tag_bit, ←(highEq x k p).1, ite_eq_left rfl, fork_ok p]
    exact List.mem_map.mpr ⟨_, ih (by unfold next; omega), rfl⟩

def trapped : List (List Nat) :=
  [[0,2,0,6,3,41,0],
   [0,2,0,6,3,7,0],
   [2,2,2,21,2,41,0],
   [2,2,2,21,2,7,0],
   [2,2,2,27,2,41,0],
   [2,2,2,27,2,7,0],
   [1,1,1,20,2,41,0],
   [1,1,1,26,2,41,0],
   [1,1,1,20,2,7,0],
   [1,1,1,20,2,7,2],
   [1,1,1,26,2,7,0],
   [1,1,1,26,2,7,2],
   [2,0,1,6,3,41,0],
   [0,1,1,6,3,41,0],
   [1,1,1,6,3,41,0],
   [0,2,0,6,3,7,2],
   [2,2,2,21,2,7,2],
   [2,2,2,27,2,7,2],
   [2,0,1,6,3,7,0],
   [2,0,1,6,3,7,2],
   [0,1,1,6,3,7,0],
   [0,1,1,6,3,7,2],
   [1,1,1,6,3,7,0],
   [1,1,1,6,3,7,2]]

def closed (w : List Nat) : Bool :=
  ((w[4]?.getD 0)/2%2 == 1) &&
  (List.range 19).all fun q => (children w q).all fun z => trapped.contains z

theorem finite_check : trapped.all closed = true := by decide +kernel

theorem impossible {x : Nat} (p : 0 < x) (k : Nat) : history x k 7 ∉ trapped := by
  intro bad
  have forever (j : Nat) : history x (k+j) 7 ∈ trapped := by
    induction j with
    | zero => exact bad
    | succ j ih =>
      have c := List.all_eq_true.mp finite_check _ ih
      rw [closed, Bool.and_eq_true] at c
      have ok := List.all_eq_true.mp c.2 _ (List.mem_range.mpr (qBound x (k+j)))
      exact List.contains_iff_mem.mp (List.all_eq_true.mp ok _ (moves p _ 7))
  let y := Ordinary.orbit 10 x 4
  let i := Middle.width ten y
  have c := List.all_eq_true.mp finite_check _ (forever i)
  rw [closed, Bool.and_eq_true, beq_iff_eq] at c
  have f : tag y (k+i) /2%2 = 1 := c.1
  rw [tag_bit,Guard.Budget.beyond y (k+i) (by unfold i; omega)] at f
  contradiction

#print axioms DecimalGap.impossible
end DecimalGap
