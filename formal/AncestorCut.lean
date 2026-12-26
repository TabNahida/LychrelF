import MiddleDigits

/-!
Read the sums of opposite digits of an integer, from the outside in.
If it is a reverse-and-add output, the two carries and a delayed high
digit must follow one of the paths retained by this finite calculation.
No disjointness of the two ends is needed.
-/
namespace AncestorCut
open Middle
variable {b : Nat} (hb : 1 < b)
set_option maxHeartbeats 2400000

abbrev State := Nat × Nat × Nat

def cut (n j : Nat) : State :=
  (upper hb n j, lower hb n j,
    if upper hb n 0 = 1 then high hb (next b n) j else 0)

/-- A column with input sum q and inward high carry H. -/
def move (b g sum : Nat) (s : State) (q H : Nat) : Option State :=
  let y := q+H-b*s.1
  let x := (q+s.2.1)%b
  let shown := if g = 1 then s.2.2 else y
  if b*s.1 ≤ q+H ∧ y < b ∧ x+shown = sum
  then some (H,(q+s.2.1)/b,if g = 1 then y else 0)
  else none

def step (b g sum : Nat) (v : List State) : List State :=
  (v.flatMap fun s => (List.range (2*b-1)).flatMap fun q =>
    [0,1].filterMap (move b g sum s q)).eraseDups

def run (b g : Nat) : List Nat → List State → List State
  | [], v => v
  | r::rs, v => run b g rs (step b g r v)

def initial (g : Nat) : State := (g, 0, g)

def blocked (b : Nat) (p : List Nat) : Bool :=
  (run b 0 p [initial 0]).isEmpty && (run b 1 p [initial 1]).isEmpty

def reads (n j : Nat) (p : List Nat) :=
  ∀ i, i < p.length → p[i]? = some (pair hb n (j+i))

theorem first {n : Nat} (pos : 0 < n) :
    cut hb n 0 = initial (upper hb n 0) := by
  have bit : upper hb n 0 ≤ 1 := bit_bound hb _ _
  have one := (grows hb n pos).2
  rcases (show upper hb n 0 = 0 ∨ upper hb n 0 = 1 by omega) with h|h
  · simp [cut,h,initial,lower,carry]
  · simp [cut,h,initial,lower,carry,one h]

theorem actual {n j : Nat} (lt : j < width hb n) :
    move b (upper hb n 0) (pair hb (next b n) j) (cut hb n j)
      (pair hb n j) (upper hb n (j+1)) = some (cut hb n (j+1)) := by
  have u := high_column hb n j lt
  have lo : pair hb n j + lower hb n j =
      b*lower hb n (j+1) + low hb (next b n) j := column hb n j
  have s : low hb (next b n) j < b := small hb _ _
  have v : high hb (next b n) (j+upper hb n 0) < b := small hb _ _
  have d : (pair hb n j + lower hb n j)/b = lower hb n (j+1) := rfl
  have r : (pair hb n j + lower hb n j)%b = low hb (next b n) j := by
    rw [lo,Nat.mul_add_mod,Nat.mod_eq_of_lt s]
  have a : b * upper hb n j ≤ pair hb n j + upper hb n (j+1) := by omega
  have w : pair hb n j + upper hb n (j+1) - b*upper hb n j =
      high hb (next b n) (j+upper hb n 0) := by omega
  have bit : upper hb n 0 ≤ 1 := bit_bound hb _ _
  simp only [move,cut,a,w,r,d,v,true_and]
  rcases (show upper hb n 0 = 0 ∨ upper hb n 0 = 1 by omega) with h|h <;>
    simp [h,pair]

theorem keep {n j : Nat} {v : List State} (lt : j < width hb n)
    (inside : cut hb n j ∈ v) :
    cut hb n (j+1) ∈ step b (upper hb n 0) (pair hb (next b n) j) v := by
  have q : pair hb n j < 2*b-1 := by
    have x : low hb n j < b := small hb _ _
    have y : high hb n j < b := small hb _ _
    unfold pair
    omega
  have h : upper hb n (j+1) ≤ 1 := bit_bound hb _ _
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,inside,
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr q,
      List.mem_filterMap.mpr ⟨_,by simp; omega,actual hb lt⟩⟩⟩)

theorem retained {n j : Nat} {v : List State} (p : List Nat)
    (room : j+p.length ≤ width hb n) (hit : reads hb (next b n) j p)
    (inside : cut hb n j ∈ v) :
    cut hb n (j+p.length) ∈ run b (upper hb n 0) p v := by
  induction p generalizing j v with
  | nil => simpa [run]
  | cons r p ih =>
    rw [List.length_cons] at room ⊢
    have firstEq := hit 0 (by simp)
    simp only [List.getElem?_cons_zero,Nat.add_zero,Option.some.injEq] at firstEq
    rw [run,firstEq,show j+(p.length+1) = j+1+p.length by omega]
    refine ih (by omega) ?_ (keep hb (by omega) inside)
    intro i hi
    have k := hit (i+1) (by simp; omega)
    rw [List.getElem?_cons_succ,show j+(i+1) = j+1+i by omega] at k
    exact k

theorem excludes {p : List Nat} (bad : blocked b p = true) {x : Nat}
    (room : p.length < width hb x) (read : reads hb x 0 p) :
    ∀ n, next b n ≠ x := by
  rintro n rfl
  have len := length_step hb n
  have ppos : 0 < n := by
    have h := positive hb (n:=next b n) (by omega)
    by_cases z : n = 0
    · simp [z,next,Ordinary.rev,Ordinary.revAcc] at h
    omega
  have alive := retained hb (j:=0) (v:=[initial (upper hb n 0)]) p
    (by omega) read (by simp [first hb ppos])
  have bit : upper hb n 0 ≤ 1 := bit_bound hb _ _
  simp only [blocked,Bool.and_eq_true,List.isEmpty_iff] at bad
  rcases (show upper hb n 0 = 0 ∨ upper hb n 0 = 1 by omega) with e|e
  · rw [e,bad.1] at alive
    exact List.not_mem_nil alive
  · rw [e,bad.2] at alive
    exact List.not_mem_nil alive

#print axioms excludes
end AncestorCut
