import GuardTime

/-!
With no new leading digit, the output is a palindrome exactly when
no input pair sum reaches the base. A zero pair after k maximal sums
guarantees that situation at the ends, independently of the interior.
-/
namespace Guard
open Middle (width low high pair lower upper next)
open Ordinary (rev orbit)
variable {b : Nat} (hb : 1 < b)

def Clear (n : Nat) := ∀ j, j < width hb n → pair hb n j < b

structure Head (n k : Nat) : Prop where
  fit : k < width hb n
  edge : ∀ j, j < k → pair hb n j = b-1
  gap : pair hb n k = 0

variable {n k : Nat}

theorem no_carry (good : Clear hb n) {j : Nat} (le : j ≤ width hb n) :
    lower hb n j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (pair hb n j + lower hb n j)/b = 0
    rw [ih (by omega),Nat.add_zero,Nat.div_eq_of_lt (good j le)]

theorem clear_pal (good : Clear hb n) (p : 0 < n) : next b n = rev b (next b n) := by
  have all (j : Nat) : upper hb n j = 0 := no_carry hb good (Nat.sub_le _ _)
  apply (pal_iff hb _).mpr
  intro j hj
  rw [(Middle.grows hb n p).1,all,Nat.add_zero] at hj
  have x := Middle.low_column hb n j
  have y := Middle.high_column hb n j hj
  rw [no_carry hb good (by omega : j ≤ width hb n),no_carry hb good hj] at x
  simp only [all,Nat.add_zero] at y
  omega

theorem ordinary_pal (p : 0 < n) (stay : upper hb n 0 = 0) :
    next b n = rev b (next b n) ↔ Clear hb n := by
  refine ⟨fun pal => ?_,fun good => clear_pal hb good p⟩
  have all (j : Nat) (h : j ≤ width hb n) : upper hb n j = 0 ∧ lower hb n j = 0 := by
    induction j with
    | zero => exact ⟨stay,rfl⟩
    | succ j ih =>
      have := ih (by omega)
      have x := Middle.low_column hb n j
      have y := Middle.high_column hb n j h
      have a : high hb (next b n) j < b := Middle.small hb _ _
      have z := (pal_iff hb _).mp pal j (by rw [(Middle.grows hb n p).1]; omega)
      simp only [stay,Nat.add_zero,this.1,Nat.mul_zero] at y
      rcases Middle.lo_bit hb n (j+1) with c|c <;> omega
  intro j h
  have y := Middle.high_column hb n j h
  simp only [stay,Nat.add_zero,(all j (by omega)).1,Nat.mul_zero] at y
  have : high hb (next b n) j < b := Middle.small hb _ _
  omega

theorem Head.highCarries (s : Head hb n k) {j : Nat} (h : j ≤ k) :
    upper hb n j = 0 := by
  have y := Middle.high_column hb n j (by have := s.fit; omega)
  have : upper hb n (j+1) ≤ 1 := Middle.bit_bound hb _ _
  by_cases stop : j = k
  · subst j
    have := s.gap
    rcases Middle.hi_bit hb n k with c|c <;> omega
  have := Head.highCarries s (j:=j+1) (by omega)
  have := s.edge j (by omega)
  rcases Middle.hi_bit hb n j with c|c <;> omega
termination_by k-j
decreasing_by omega

theorem Head.result (s : Head hb n k) : Ends hb (next b n) k ∧
    (next b n = rev b (next b n) ↔ Clear hb n) := by
  have p := Middle.positive hb (n:=n) (by have := s.fit; omega)
  have stay := Head.highCarries hb s (Nat.zero_le _)
  have all (j : Nat) (h : j ≤ k) : lower hb n j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (pair hb n j + lower hb n j)/b = 0
      rw [ih (by omega),s.edge j h,Nat.add_zero,Nat.div_eq_of_lt (by omega)]
  refine ⟨⟨by have := s.fit; have := Middle.length_step hb n; omega,?_⟩,
    ordinary_pal hb p stay⟩
  intro j h
  have x := Middle.low_column hb n j
  have y := Middle.high_column hb n j (by have := s.fit; omega)
  have p := Head.highCarries hb s (j:=j) (by omega)
  have z := Head.highCarries hb s (j:=j+1) h
  simp only [stay,Nat.add_zero,p,Nat.mul_zero,z] at y
  rw [all j (by omega),all (j+1) h,Nat.mul_zero] at x
  have := s.edge j h
  omega

def Avoid (b n t : Nat) : Prop :=
  ∀ j, 0 < j → j ≤ t → orbit b n j ≠ rev b (orbit b n j)

theorem head_iff {t : Nat} (s : Head hb n k)
    (later : ∀ i, 0 < i → i ≤ t → orbit b (next b n) i ≠ rev b (orbit b (next b n) i)) :
    Avoid b n (t+1) ↔ ¬Clear hb n := by
  constructor
  · exact fun ok hit => ok 1 (by omega) (by omega) ((Head.result hb s).2.mpr hit)
  · intro miss j p h
    cases j with
    | zero => omega
    | succ i =>
      by_cases z : i = 0
      · subst i
        exact fun pal => miss ((Head.result hb s).2.mp pal)
      rw [show i+1 = 1+i by omega,Middle.shift]
      exact later i (by omega) (by omega)

#print axioms Guard.ordinary_pal
#print axioms Guard.Head.result
end Guard
