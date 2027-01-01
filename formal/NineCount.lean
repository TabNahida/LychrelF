import NineStep

/-! Each node represents a union of possible carry states. A digit sum
can lead to several states, but contributes only one child union and
one weight per digit sum. This keeps the count a lower bound even if
the underlying transducer has several accepting paths for a given word. -/
namespace Nine
open PellMiddle
open PellRows (face)
open PellCut (sums center)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Node where
  states : List Nat
  data : Nat

abbrev Edges := List (Nat × Node)

def accepts (x : Node) (w : W) := ∃ u ∈ x.states, route 9 u w

def covers (x y : Node) (q : Nat) : Bool :=
  y.states.all fun v => x.states.any fun u => link 9 u v q

def good (x : Node) : Nat → Edges → Bool
  | _, [] => true
  | k, (q,y)::es =>
      decide (k ≤ q) && decide (q < 19) && covers x y q && good x (q+1) es

def wt (q : Nat) := min (q+1) (19-q)
def score (f : Node → Nat) : Edges → Nat
  | [] => 0
  | (q,y)::es => wt q*f y + score f es

noncomputable def count (n : Nat) (x : Node) := tally n (accepts x)

variable {x y : Node} {k q n : Nat} {es : Edges} {w : W}

private theorem cost (h : q < 19) : splits q = wt q := by
  have z : ∀ i ∈ List.range 19, splits i = wt i := by decide +kernel
  exact z q (List.mem_range.mpr h)

private theorem move (h : covers x y q = true) (sz : 2 ≤ w.length)
    (e : face [q] (accepts y) w) : accepts x w := by
  obtain ⟨i,j,z,rfl⟩ := PellCut.unpad w sz
  rw [PellRows.pair,face] at e
  obtain ⟨eq,u,um,t⟩ := e
  obtain ⟨v,vm,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u um)
  exact ⟨v,vm,lift i j eq.symm r t⟩

def piece : Edges → W → Prop
  | [], _ => False
  | (q,y)::es, w => face [q] (accepts y) w ∨ piece es w

private theorem part (h : good x k es = true) (sz : 2 ≤ w.length)
    (p : piece es w) : k ≤ sums w 0 ∧ accepts x w := by
  induction es generalizing k with
  | nil => exact False.elim p
  | cons t es ih =>
    obtain ⟨q,y⟩ := t
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases p with e|e
    · exact ⟨by rw [e.1]; exact h.1.1.1,move h.1.2 sz e⟩
    obtain ⟨l,g⟩ := ih h.2 e
    exact ⟨Nat.le_trans h.1.1.1 (by omega),g⟩

private theorem accounted (h : good x k es = true) (n : Nat) :
    tally (n+2) (piece es) = score (count n) es := by
  induction es generalizing k with
  | nil => exact empty _
  | cons t es ih =>
    obtain ⟨q,y⟩ := t
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    have dis (v : W) (l : v.length=n+2) (e : face [q] (accepts y) v)
        (f : piece es v) : False := by
      have g := (part h.2 (by omega) f).1
      rw [e.1] at g
      omega
    change tally (n+2) (fun w => face [q] (accepts y) w ∨ piece es w) = _
    have a : tally (n+2) (face [q] (accepts y)) = wt q*count n y := by
      have u := PellRows.count n [q] (accepts y)
      simp only [List.length_cons,List.length_nil,PellRows.prod,Nat.mul_one,cost h.1.1.2] at u
      exact u
    rw [PellCount.split _ _ _ dis,a,ih h.2,score]

theorem advance (h : good x k es = true) (n : Nat) :
    score (count n) es ≤ count (n+2) x := by
  rw [← accounted h]
  apply PellLengths.mono
  exact fun _ len e => (part h (by omega) e).2

def along (R : Node → Prop) : Edges → Prop
  | [] => True
  | (_,y)::es => R y ∧ along R es

theorem weighted {R : Node → Prop} {f : Node → Nat} {p b : Nat}
    (h : good x k es = true) (e : along R es)
    (le : ∀ y, R y → p*f y ≤ b*count n y) :
    p*score f es ≤ b*count (n+2) x := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (advance h n))
  clear h
  induction es with
  | nil => simp [score]
  | cons t es ih =>
    obtain ⟨q,y⟩ := t
    have a := Nat.mul_le_mul_left (wt q) (le y e.1)
    rw [score,score,Nat.mul_add,Nat.mul_add b,Nat.mul_left_comm p (wt q),
      Nat.mul_left_comm b (wt q)]
    exact Nat.add_le_add a (ih e.2)

end Nine
