import RecordAutomaton
import RecordPivots

/-!
Mode 0 is between pairs, mode 1 splits an equal pair and mode 2
splits a disjoint pair. The row id is the state plus 26 for a
pending one. The low input bit is ignored between pairs.
-/
namespace RecordRank

def p0 : List Pivot :=
  [(1,0,20), (0,0,21), (3,0,18), (2,0,19), (5,0,16),
   (4,0,17), (7,0,14), (6,0,15), (9,0,12), (8,0,13),
   (11,0,10), (10,0,11), (13,0,8), (12,0,9), (15,0,6),
   (14,0,7), (17,0,4), (16,0,5), (19,0,2), (18,0,3),
   (20,0,1), (21,0,26), (25,22,0), (24,23,0), (23,24,0),
   (22,25,0)]

def p1 : List Pivot :=
  [(1,0,19), (0,0,20), (3,0,17), (2,0,18), (5,0,15),
   (4,0,16), (7,0,13), (6,0,14), (9,0,11), (8,0,12),
   (11,0,9), (10,0,10), (13,0,7), (12,0,8), (15,0,5),
   (14,0,6), (17,0,3), (16,0,4), (19,0,1), (18,0,2),
   (20,0,25), (24,22,0), (23,23,0), (22,24,0), (51,26,0),
   (45,51,0)]

def p2 : List Pivot :=
  [(0,0,20), (51,0,21), (2,0,18), (1,0,19), (4,0,16),
   (3,0,17), (6,0,14), (5,0,15), (8,0,12), (7,0,13),
   (10,0,10), (9,0,11), (12,0,8), (11,0,9), (14,0,6),
   (13,0,7), (16,0,4), (15,0,5), (18,0,2), (17,0,3),
   (19,0,1), (20,0,51), (21,0,27), (24,22,0), (23,23,0),
   (22,24,0), (45,25,0), (25,26,0)]

def pivots (a : Nat) := if a=0 then p0 else if a=1 then p1 else p2
def rows (a : Nat) : Nat := if a=0 then 26 else 52
def bound (a : Nat) : Nat := if a=2 then 28 else 26

def next (a r : Nat) (low : Bool) : Nat :=
  let s := r%26
  let high := decide (26 ≤ r)
  if a=0 then s
  else if a=1 then (if high == low then step s high else 26)
  else if high && low then 26 else step s (high || low)

def entry (a r j : Nat) : Bool :=
  if j < rows a then finish false (run (next a r (decide (26 ≤ j))) (probe (j%26)))
  else false

def liftEntry (a k : Nat) (odd : Bool) (r j : Nat) : Bool :=
  if j < rows a then finish odd
    (run (next a r (decide (26 ≤ j))) (probe (j%26) ++ pad k))
  else false

def zero (a r : Nat) : Bool := next a r false == 26 && next a r true == 26
def same (a r t : Nat) : Bool :=
  next a r false == next a t false && next a r true == next a t true

def width (a : Nat) : Bool :=
  (pivots a).length == bound a &&
  (pivots a).all (fun p => decide (p.1 < rows a)) &&
  decide (((pivots a).map Prod.fst).Nodup) &&
  (List.range (rows a)).all (fun r =>
      (Nat.ble (next a r false) 26 && Nat.ble (next a r true) 26) &&
      (zero a r || (pivots a).any (fun p => same a r p.1)))

set_option maxHeartbeats 42000000
set_option maxRecDepth 16000

theorem triangular : (List.range 3).all (fun a => width a && valid (entry a) (pivots a)) = true := by
  decide +kernel

theorem count {a : Nat} (ha : a < 3) :
    (pivots a).length = bound a ∧ (∀ p ∈ pivots a, p.1 < rows a) ∧
    ((pivots a).map Prod.fst).Nodup := by
  have e := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triangular a (List.mem_range.mpr ha))).1
  simp only [width,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1.1.1,e.1.1.2,e.1.2⟩

theorem options {a r : Nat} (ha : a < 3) (hr : r < rows a) :
    (∀ y, next a r y ≤ 26) ∧
    ((∀ y, next a r y = 26) ∨ (∃ p ∈ pivots a, ∀ y, next a r y = next a p.1 y)) := by
  have e := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triangular a (List.mem_range.mpr ha))).1
  have u := List.all_eq_true.mp (Bool.and_eq_true_iff.mp e).2 r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true_iff,List.any_eq_true,Nat.ble_eq,
             zero,same,beq_iff_eq] at u
  constructor
  · intro y; cases y; exact u.1.1; exact u.1.2
  rcases u.2 with g|⟨p,h,x,y⟩
  · left; intro z; cases z; exact g.1; exact g.2
  · right; exact ⟨p,h,fun z => by cases z; exact x; exact y⟩

theorem spans {a r : Nat} (ha : a < 3) (hr : r < rows a) (odd : Bool) :
    (∀ y w, finish odd (run (next a r y) w) = false) ∨
    (∃ p ∈ pivots a, ∀ y w, finish odd (run (next a r y) w) =
                            finish odd (run (next a p.1 y) w)) := by
  rcases (options ha hr).2 with e|⟨p,h,f⟩
  · left; intro y w; rw [e,dead]; cases odd <;> rfl
  · right; exact ⟨p,h,fun y w => by rw [f]⟩

theorem step_bound (s : Nat) (h : s < 26) (b : Bool) : step s b ≤ 26 := by
  unfold step
  repeat' (first | omega | split)

theorem probed {a : Nat} (k : Nat) (odd : Bool) : liftEntry a k odd = entry a := by
  funext r j
  unfold liftEntry entry
  split
  · have h : next a r (decide (26 ≤ j)) ≤ 26 := by
      have h : r % 26 < 26 := Nat.mod_lt _ (by decide)
      unfold next
      dsimp only
      repeat' (first | omega | apply step_bound _ h | split)
    exact (response (Nat.mod_lt j (by decide)) h _ _).2
  · rfl

theorem basis {a : Nat} (ha : a < 3) (k : Nat) (odd : Bool)
    {K : Type u} {z : K} {add : K → K → K}
    (unit : ∀ b, add z b = b) (cancel : ∀ b d, add b d = d → b = z)
    (c : Nat → K) (h : ∀ j, dot z add c (liftEntry a k odd) j (pivots a) = z) :
    ∀ p ∈ pivots a, c p.1 = z := by
  rw [probed] at h
  exact independent unit cancel c
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp triangular a (List.mem_range.mpr ha))).2 h

#print axioms RecordRank.triangular
#print axioms RecordRank.count
#print axioms RecordRank.options
#print axioms RecordRank.spans
#print axioms RecordRank.probed
#print axioms RecordRank.basis
end RecordRank
