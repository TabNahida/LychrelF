import CopyColumns
import RunCertificate

/-!
A lower bound for the time to a decimal palindrome, given only the
first few opposite sums. In addition to these sums we remember when
the incoming carry on the high side has to be zero at the next step.
-/
namespace DecimalDelay
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (next pair low high upper lower)
set_option maxHeartbeats 1300000

/-- At a growth step a high zero and these two carries rule out a
returning carry. The contrary would force a nine at every deeper sum. -/
theorem noReturn {x : Nat} (pos : 0 < x) (rise : upper ten x 0 = 1)
    (j : Nat) (a : upper ten x j = 1) (b : lower ten x j = 0)
    (zero : high ten (next 10 x) j = 0) : upper ten (next 10 x) j = 0 := by
  by_cases bad : upper ten (next 10 x) j = 0
  · exact bad
  have chain (k : Nat) :
      upper ten x (j+k) = 1 ∧ lower ten x (j+k) = 0 ∧
      high ten (next 10 x) (j+k) = 0 ∧ upper ten (next 10 x) (j+k) = 1 := by
    induction k with
    | zero =>
      have := hiBound (next 10 x) j
      exact ⟨a,b,zero,show upper ten (next 10 x) j = 1 by omega⟩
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
      have lo : low ten (next 10 x) (j+k) = 9 := by omega
      have q : pair ten x (j+k) = 9 := by omega
      rw [q] at h l
      have a1 : upper ten x (j+k+1)=1 := by omega
      have a2 : upper ten (next 10 x) (j+k+1)=1 := by omega
      rw [a1] at h
      exact ⟨a1, l.1, h.2, a2⟩
  have u := chain (Middle.width ten x)
  have v := Guard.Budget.beyond x (j+Middle.width ten x) (by omega)
  omega

def block (f : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => f i :: block f (i+1) k

theorem length (f : Nat → Nat) (i k : Nat) : (block f i k).length = k := by
  induction k generalizing i <;> simp_all [block]

theorem extend (f : Nat → Nat) (i k : Nat) :
    block f i (k+1) = block f i k ++ [f (i+k)] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [block, ih, block.eq_2 f i, List.cons_append, show i+1+k=i+(k+1) by omega]

theorem take {k n : Nat} (f : Nat → Nat) (i : Nat) (h : n ≤ k) :
    (block f i k).take n = block f i n := by
  induction k generalizing i n with
  | zero => rw [show n=0 by omega]; rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n => rw [block, List.take_succ_cons, block, ih _ (by omega)]

abbrev seen (x k : Nat) := block (pair ten x) 0 k

structure Columns where
  top : Nat
  bottom : Nat
  units : List Nat
  heads : List Nat

def add : List Nat → Nat → Nat → Columns
  | [], c, h => ⟨h,c,[],[]⟩
  | q::qs, c, h =>
    let r := add qs ((q+c)/10) h
    ⟨(q+r.top)/10, r.bottom, (q+c)%10 :: r.units, (q+r.top)%10 :: r.heads⟩

theorem columns {x : Nat} (pos : 0 < x) (j k : Nat) :
    add (block (pair ten x) j k) (lower ten x j) (upper ten x (j+k)) =
    ⟨upper ten x j,lower ten x (j+k),block (low ten (next 10 x)) j k,
       block (high ten (next 10 x)) (j+upper ten x 0) k⟩ := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hi,hd⟩ := highEq x j pos
    obtain ⟨lo,ld⟩ := lowEq x j
    rw [block, add, ←lo, show j+(k+1)=j+1+k by omega, ih]
    simp only [←hi, ←hd, ←ld, block.eq_2 _ j k, block.eq_2 _ (j+upper ten x 0) k,
      show j+1+upper ten x 0=j+upper ten x 0+1 by omega]

def Columns.full (r : Columns) :=
  if r.top = 1 then 1::r.heads else r.heads

theorem full {x : Nat} (pos : 0 < x) (k : Nat) :
    (add (seen x k) 0 (upper ten x k)).full =
    block (high ten (next 10 x)) 0 (k+upper ten x 0) := by
  have h := columns pos 0 k
  rw [Nat.zero_add, show lower ten x 0 = 0 by rfl] at h
  rw [seen,h,Columns.full]
  rcases Middle.bit ten (n:=x) (j:=0) with a|a
  · simp [a]
  · simp only [a, ite_true, block, (Middle.grows ten x pos).2 a]

def locked (q : List Nat) (bit : Nat) : Bool :=
  let r := add q 0 bit
  r.top == 1 && bit == 1 && r.bottom == 0 && r.full.getLast? == some 0

theorem soundLock {x : Nat} (pos : 0 < x) (k : Nat)
    (h : locked (seen x k) (upper ten x k) = true) :
    upper ten (next 10 x) k = 0 := by
  have c := columns pos 0 k
  rw [Nat.zero_add, show lower ten x 0 = 0 by rfl] at c
  simp only [locked, Bool.and_eq_true, beq_iff_eq, full pos] at h
  simp only [seen,c] at h
  obtain ⟨⟨⟨a,b⟩,d⟩,z⟩ := h
  apply noReturn pos a k b d
  rw [a,extend,List.getLast?_concat,Nat.zero_add] at z
  exact Option.some.inj z

def out (q : List Nat) (bit : Nat) :=
  let r := add q 0 bit
  List.zipWith (·+·) r.units (r.full.take q.length)

def different (q : List Nat) (bit : Nat) :=
  let r := add q 0 bit
  r.units != r.full.take q.length

theorem output {x : Nat} (pos : 0 < x) (k : Nat) :
    out (seen x k) (upper ten x k) = seen (next 10 x) k ∧
    (different (seen x k) (upper ten x k) = true →
      next 10 x ≠ Ordinary.rev 10 (next 10 x)) := by
  have c := columns pos 0 k
  rw [Nat.zero_add,show lower ten x 0 = 0 by rfl] at c
  simp only [out, different, full pos]
  simp only [seen, c, length,
    take _ _ (Nat.le_add_right k (upper ten x 0))]
  constructor
  · suffices s : ∀ i, List.zipWith (·+·) (block (low ten (next 10 x)) i k)
        (block (high ten (next 10 x)) i k) = block (pair ten (next 10 x)) i k from s 0
    clear c
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro i
      rw [block, block, List.zipWith_cons_cons, ih, block.eq_2 _ i]
      rfl
  · intro z eq
    have same := (Ordinary.palindrome ten _).mp eq
    have e : low ten (next 10 x) = high ten (next 10 x) := by
      unfold low high
      rw [←same]
    simp [e] at z

def guard (x t : Nat) := ∀ i, 0 < i → i ≤ t →
  Ordinary.orbit 10 x i ≠ Ordinary.rev 10 (Ordinary.orbit 10 x i)

def Safe (q : List Nat) (lock : Bool) (t : Nat) : Prop :=
  ∀ x, 0 < x → seen x q.length = q → (lock = true → upper ten x q.length = 0) → guard x t

theorem done : Safe [] false 0 := by
  intro x _ _ _ i a b
  omega

def allows (q : List Nat) (f : Bool) (v : List Nat) (b : Bool) : Prop :=
  v.length ≤ q.length ∧ q.take v.length = v ∧ (b = true → f = true ∧ v.length = q.length)

instance (q v : List Nat) (f b : Bool) : Decidable (allows q f v b) := by
  unfold allows
  infer_instance

theorem weaken {q v : List Nat} {f b : Bool} {m n : Nat}
    (s : Safe v b m) (h : allows q f v b ∧ n ≤ m) : Safe q f n := by
  intro x p matchq lock i hi le
  obtain ⟨⟨size,eq,need⟩,bound⟩ := h
  have e := congrArg (List.take v.length) matchq
  rw [seen,take _ _ size,eq] at e
  exact s x p e (fun t => by rw [(need t).2]; exact lock (need t).1)
    i hi (Nat.le_trans le bound)

theorem shift (x i : Nat) :
    Ordinary.orbit 10 x (i+1) = Ordinary.orbit 10 (next 10 x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Ordinary.orbit, ih, Ordinary.orbit.eq_2 10 (next 10 x)]

def Valid (q : List Nat) (bit : Nat) (v : List Nat) (b : Bool) (m n : Nat) : Prop :=
  different q bit = true ∧ allows (out q bit) (locked q bit) v b ∧ n ≤ m

instance (q v : List Nat) (bit m n : Nat) (b : Bool) : Decidable (Valid q bit v b m n) := by
  unfold Valid
  infer_instance

theorem edge {q v : List Nat} {m n bit : Nat} {b : Bool}
    (s : Safe v b m) (ok : Valid q bit v b m n) {x : Nat} (p : 0 < x)
    (matchq : seen x q.length = q) (c : bit = upper ten x q.length) : guard x (n+1) := by
  have a := output p q.length
  have d := soundLock p q.length
  rw [matchq,←c] at a d
  have tail : Safe (out q bit) (locked q bit) n := weaken s ok.2
  rw [a.1] at tail
  have len : (seen (next 10 x) q.length).length = q.length := length _ _ _
  have safe := tail (next 10 x) (by unfold next; omega) (by rw [len]) (by rw [len]; exact d)
  intro i hi le
  cases i with
  | zero => omega
  | succ i =>
    rw [shift]
    by_cases z : i=0
    · subst i
      exact a.2 ok.1
    · exact safe i (by omega) (by omega)

theorem fork {q a b : List Nat} {r s f : Bool} {n i j : Nat}
    (u : Safe a r i) (v : Safe b s j)
    (h : Valid q 0 a r i n ∧ (f = false → Valid q 1 b s j n)) :
    Safe q f (n+1) := by
  intro x p eq mark
  rcases Middle.bit ten (n:=x) (j:=q.length) with zero|one
  · exact edge u h.1 p eq zero.symm
  · have off : f = false := by
      cases f with
      | false => rfl
      | true => exact False.elim (by have := mark rfl; omega)
    exact edge v (h.2 off) p eq one.symm

theorem split {q : List Nat} {n : Nat}
    (nextPair : ∀ i, i < 19 → Safe (q ++ [i]) false n) :
    Safe q false n := by
  intro x p eq _
  apply nextPair (pair ten x q.length) (qBound _ _) x p _ (by simp)
  rw [List.length_append,List.length_singleton,seen,extend,Nat.zero_add]
  exact congrArg (· ++ [pair ten x q.length]) eq

theorem fan {P : Nat → Prop}
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (h17 : P 17)
    (h18 : P 18) :
    ∀ i, i < 19 → P i := by
  intro i lt
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

theorem nonzero {P : Nat → Prop}
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (h17 : P 17)
    (h18 : P 18) :
    ∀ i, 0 < i → i < 19 → P i := by
  intro i pos lt
  have h : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

#print axioms DecimalDelay.noReturn
#print axioms DecimalDelay.fork
#print axioms DecimalDelay.split
end DecimalDelay
