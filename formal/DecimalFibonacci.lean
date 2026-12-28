/-!
A sharp bound for a four-state counter. A step with an even opposite
sum swaps the two unequal states. An odd sum can only use a subgraph
of the transfer below. The digits 9 realize every one of its branches.
-/
namespace DecimalAncestor
set_option maxHeartbeats 800000

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

theorem fibStep (j : Nat) : fib (j+2) = fib j + fib (j+1) := by rw [fib]

theorem increasing (i : Nat) : fib i ≤ fib (i+1) := by
  cases i with
  | zero => decide
  | succ j => rw [fibStep]; omega

theorem monotone {i j : Nat} (h : i ≤ j) : fib i ≤ fib j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (increasing _)

theorem positive {j : Nat} (h : 1 ≤ j) : 1 ≤ fib j :=
  Nat.le_trans (by decide : 1 ≤ fib 1) (monotone h)

structure Four where
  a : Nat -- (0,0)
  b : Nat -- (1,1)
  c : Nat -- (1,0)
  d : Nat -- (0,1)
  deriving DecidableEq

def start : Four := ⟨1,0,0,0⟩
def Four.turn (s : Four) : Bool → Four
  | false => ⟨s.a,s.b,s.d,s.c⟩
  | true => ⟨s.d,s.c,s.a+s.c,s.b+s.d⟩

def Four.equal (s : Four) : Nat := s.a+s.b
def Four.total (s : Four) : Nat := s.equal+s.c+s.d
def Four.fromZero (s : Four) : Nat := s.a+s.c
def Four.fromOne (s : Four) : Nat := s.b+s.d

def score (w : List Bool) := w.foldl Four.turn start

def boundEven (n : Nat) := max 1 (fib (n-1))
def boundOdd (n : Nat) := (fib (n+1)+1)/2

def Balanced (s : Four) (k : Nat) : Prop :=
  s.a ≤ s.b+k ∧ s.b ≤ s.a+k ∧ s.c ≤ s.d+k ∧ s.d ≤ s.c+k ∧
  s.a+s.c ≤ s.b+s.d+k ∧ s.b+s.d ≤ s.a+s.c+k

theorem rotate {s : Four} {k : Nat} (h : Balanced s k) :
    Balanced (s.turn true) k := by
  simp only [Balanced, Four.turn] at *
  omega

theorem reflect {s : Four} {k : Nat} (h : Balanced s k) :
    Balanced (s.turn false) (k+k) := by
  simp only [Balanced, Four.turn] at *
  omega

structure Invariant (s : Four) (m e : Nat) : Prop where
  pop : s.total = fib (m+1)
  mixed : s.c+s.d = fib m
  bal : e = 0 → Balanced s 1
  almost : e = 1 → Balanced s 2

theorem invariants (w : List Bool) :
    ∃ m e, m+e = w.length ∧ Invariant (score w) m e := by
  suffices ∀ v : List Bool, ∀ s m e, Invariant s m e →
      ∃ i j, i+j = v.length+m+e ∧ Invariant (v.foldl Four.turn s) i j by
    simpa [score] using this w start 0 0
      ⟨by decide, by decide, fun _ => by unfold Balanced start; decide, by omega⟩
  intro v
  induction v with
  | nil =>
    intro s m e h
    exact ⟨m,e,by simp,h⟩
  | cons x v ih =>
    intro s m e h
    cases x with
    | false =>
      have a : Invariant (s.turn false) m (e+1) := by
        refine ⟨?_,?_,by omega,fun z => reflect (h.bal (by omega))⟩
        · have u := h.pop
          simp only [Four.total,Four.equal,Four.turn] at *
          omega
        · have u := h.mixed
          simp only [Four.turn]
          omega
      obtain ⟨i,j,q,r⟩ := ih _ _ _ a
      exact ⟨i,j,by simp only [List.length_cons]; omega,r⟩
    | true =>
      have a : Invariant (s.turn true) (m+1) e := by
        refine ⟨?_,?_,fun z => rotate (h.bal z),fun z => rotate (h.almost z)⟩
        · have u := h.pop
          have b := h.mixed
          rw [fibStep]
          simp only [Four.total,Four.equal,Four.turn] at *
          omega
        · have u := h.pop
          simp only [Four.total,Four.equal,Four.turn] at *
          omega
      obtain ⟨i,j,q,r⟩ := ih _ _ _ a
      exact ⟨i,j,by simp only [List.length_cons]; omega,r⟩

theorem even (w : List Bool) : (score w).equal ≤ boundEven w.length := by
  obtain ⟨m,e,sz,h⟩ := invariants w
  have t := h.pop
  have b := h.mixed
  unfold Four.total at t
  unfold boundEven
  cases m with
  | zero =>
    have : fib (0+1) = 1 := by decide
    omega
  | succ j =>
    rw [fibStep] at t
    have := monotone (show j ≤ w.length-1 by omega)
    omega

theorem odd (w : List Bool) :
    max (score w).fromZero (score w).fromOne ≤ boundOdd w.length := by
  obtain ⟨m,e,sz,h⟩ := invariants w
  have t := h.pop
  unfold Four.total Four.equal at t
  unfold boundOdd Four.fromZero Four.fromOne
  by_cases a : e = 0
  · have b := h.bal a
    unfold Balanced at b
    rw [show w.length=m by omega]
    omega
  by_cases c : m = 0
  · have f := positive (show 1 ≤ w.length+1 by omega)
    rw [c] at t
    have : fib (0+1) = 1 := by decide
    omega
  by_cases z : e = 1
  · have b := h.almost z
    unfold Balanced at b
    have f := positive (show 1 ≤ m by omega)
    rw [show w.length+1=m+2 by omega, fibStep]
    omega
  · have f := monotone (show m+1 ≤ w.length-1 by omega)
    have p := increasing (w.length-1)
    have r := fibStep (w.length-1)
    rw [show w.length-1+2=w.length+1 by omega] at r
    omega

def full (k : Nat) := score (List.replicate k true)

theorem fullInvariant (k : Nat) : Invariant (full k) k 0 := by
  induction k with
  | zero =>
    exact ⟨by decide, by decide, fun _ => by unfold Balanced full score start; decide, by omega⟩
  | succ k ih =>
    have update : full (k+1) = (full k).turn true := by
      unfold full score
      have app (j : Nat) : List.replicate (j+1) true = List.replicate j true ++ [true] := by
        induction j with
        | zero => rfl
        | succ j hi => exact congrArg (List.cons true) hi
      rw [app k, List.foldl_append]
      rfl
    rw [update]
    refine ⟨?_,?_,fun z => rotate (ih.bal z),by omega⟩
    · have u := ih.pop
      have b := ih.mixed
      rw [fibStep]
      simp only [Four.total,Four.equal,Four.turn] at *
      omega
    · have u := ih.pop
      simp only [Four.total,Four.equal,Four.turn] at *
      omega

theorem fullEven {k : Nat} (h : 2 ≤ k) : (full k).equal = boundEven k := by
  have a := (fullInvariant k).pop
  have b := (fullInvariant k).mixed
  have c := fibStep (k-1)
  rw [show k-1+2=k+1 by omega, show k-1+1=k by omega] at c
  have := positive (show 1 ≤ k-1 by omega)
  unfold boundEven Four.total at *
  omega

theorem fullOdd (k : Nat) :
    max (full k).fromZero (full k).fromOne = boundOdd k := by
  have a := (fullInvariant k).pop
  have b := (fullInvariant k).bal rfl
  unfold Balanced at b
  unfold Four.total Four.equal at a
  unfold boundOdd Four.fromZero Four.fromOne
  omega

#print axioms fullEven
#print axioms fullOdd
#print axioms even
#print axioms odd
end DecimalAncestor
