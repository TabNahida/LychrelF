import DecimalDelay

/-! The other one-step carry restriction for overlapping decimal ends.
Together with noReturn it justifies the two nontrivial values of the
incoming-carry constraint in the five-pair search. -/
namespace DecimalDelay
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (next pair low high upper lower)
set_option maxHeartbeats 1300000

/-- A high nine and the opposite pair of incoming carries force a one
at the next step. A zero would propagate a high nine past the word. -/
theorem mustReturn {x : Nat} (pos : 0 < x) (rise : upper ten x 0 = 1)
    (j : Nat) (a : upper ten x j = 0) (b : lower ten x j = 1)
    (nine : high ten (next 10 x) j = 9) : upper ten (next 10 x) j = 1 := by
  by_cases ok : upper ten (next 10 x) j = 1
  · exact ok
  have chain (k : Nat) :
      upper ten x (j+k) = 0 ∧ lower ten x (j+k) = 1 ∧
      high ten (next 10 x) (j+k) = 9 ∧ upper ten (next 10 x) (j+k) = 0 := by
    induction k with
    | zero =>
      have := hiBound (next 10 x) j
      exact ⟨a,b,nine,show upper ten (next 10 x) j = 0 by omega⟩
    | succ k ih =>
      have h := highEq x (j+k) pos
      have t := highEq (next 10 x) (j+k) (by unfold next; omega)
      have l := lowEq x (j+k)
      have := qBound x (j+k)
      have u := hiBound x (j+k+1)
      have v := hiBound (next 10 x) (j+k+1)
      rw [rise] at h
      unfold pair at t
      rw [Nat.add_succ,Nat.succ_eq_add_one]
      rw [ih.1] at h
      rw [ih.2.1] at l
      rw [ih.2.2.1,ih.2.2.2] at t
      have lo : low ten (next 10 x) (j+k) = 0 := by omega
      have q : pair ten x (j+k) = 9 := by omega
      rw [q] at h l
      have a1 : upper ten x (j+k+1)=0 := by omega
      have a2 : upper ten (next 10 x) (j+k+1)=0 := by omega
      rw [a1] at h
      exact ⟨a1, l.1, h.2, a2⟩
  let y := next 10 x
  have u := (chain (Middle.width ten y)).2.2.1
  have v := (Guard.Budget.zeros y (j+Middle.width ten y) (by omega)).2
  change high ten y (j+Middle.width ten y) = 9 at u
  omega

def oneLocked (q : List Nat) (bit : Nat) : Bool :=
  let r := add q 0 bit
  r.top == 1 && bit == 0 && r.bottom == 1 && r.full.getLast? == some 9

theorem soundOne {x : Nat} (pos : 0 < x) (k : Nat)
    (h : oneLocked (seen x k) (upper ten x k) = true) :
    upper ten (next 10 x) k = 1 := by
  have c := columns pos 0 k
  rw [Nat.zero_add, show lower ten x 0 = 0 by rfl] at c
  simp only [oneLocked, Bool.and_eq_true, beq_iff_eq, full pos] at h
  simp only [seen,c] at h
  obtain ⟨⟨⟨a,b⟩,d⟩,z⟩ := h
  apply mustReturn pos a k b d
  rw [a,extend,List.getLast?_concat,Nat.zero_add] at z
  exact Option.some.inj z

/-- Values zero and one specify the next carry. Two permits either. -/
def mark (q : List Nat) (bit : Nat) :=
  if locked q bit then 0 else if oneLocked q bit then 1 else 2

theorem mark_correct {x : Nat} (pos : 0 < x) (k : Nat) :
    let f := mark (seen x k) (upper ten x k)
    f = 2 ∨ f = upper ten (next 10 x) k := by
  unfold mark
  split
  · next hz => exact .inr (soundLock pos k hz).symm
  · split
    · next ho => exact .inr (soundOne pos k ho).symm
    · exact .inl rfl

def avoid : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, q, flag =>
    [0,1].all fun c => (flag != 2 && c != flag) ||
      (different q c && avoid n (out q c) (mark q c))

theorem avoid_correct {x : Nat} (pos : 0 < x) (k flag n : Nat)
    (ok : flag = 2 ∨ flag = upper ten x k)
    (test : avoid n (seen x k) flag = true) : guard x n := by
  induction n generalizing x flag with
  | zero => intro i hi le; omega
  | succ n ih =>
    let c := upper ten x k
    have bit : c ∈ [0,1] := by
      rcases Middle.bit ten (n:=x) (j:=k) with h|h <;> simp [c,h]
    rw [avoid, List.all_eq_true] at test
    have sel := test c bit
    have same : (flag != 2 && c != flag) = false := by
      rcases ok with h|h <;> simp [c,h]
    rw [same, Bool.false_or, Bool.and_eq_true] at sel
    have outEq := output pos k
    rw [show c = upper ten x k from rfl, outEq.1] at sel
    intro i hi le
    cases i with
    | zero => omega
    | succ i =>
      rw [shift]
      by_cases z : i = 0
      · subst i
        exact outEq.2 sel.1
      · exact ih (x:=next 10 x) (by unfold next; omega) _ (mark_correct pos k) sel.2 i (by omega) (by omega)

#print axioms DecimalDelay.mustReturn
#print axioms DecimalDelay.avoid_correct
end DecimalDelay
