import Init

/-!
A finite certificate for a family of counts. A collision of four vectors,
checked at every coordinate, propagates through any fixed nonnegative
matrix. The outer and inner words are the initial vector and final row.
-/
namespace DecimalBranch
abbrev Row := List (Nat × Nat)
abbrev Vector := List Nat

def entry (v : Vector) (i : Nat) : Nat := (v[i]?).getD 0

def dot (r : Row) (v : Vector) : Nat :=
  match r with
  | [] => 0
  | (i,a)::xs => a * entry v i + dot xs v

def advance (m : List Row) (v : Vector) : Vector := m.map (fun r => dot r v)

def orbit (m : List Row) (v : Vector) : Nat → Vector
  | 0 => v
  | n+1 => advance m (orbit m v n)

def balance (s q : Nat) (a b c d : Vector) : Prop :=
  ∀ i, entry d i + (s*q)*entry a i = s*entry c i + q*entry b i

def check (s q : Nat) (a b c d : Vector) : Bool :=
  decide (b.length = a.length ∧ c.length = a.length ∧ d.length = a.length) &&
  (List.range a.length).all (fun i =>
    decide (entry d i + (s*q)*entry a i = s*entry c i + q*entry b i))

variable {s q : Nat} {a b c d : Vector}

theorem sound (h : check s q a b c d = true) : balance s q a b c d := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  intro i
  by_cases hi : i < a.length
  · exact h.2 i hi
  · have zero (v : Vector) (hv : v.length = a.length) : entry v i = 0 := by
      simp [entry,List.getElem?_eq_none (show v.length ≤ i by omega)]
    rw [zero a rfl,zero b h.1.1,zero c h.1.2.1,zero d h.1.2.2]
    simp

theorem row (h : balance s q a b c d) (r : Row) :
    dot r d + (s*q)*dot r a = s*dot r c + q*dot r b := by
  induction r with
  | nil => simp [dot]
  | cons pair r ih =>
    obtain ⟨i,t⟩ := pair
    have u := congrArg (fun x => t*x) (h i)
    simp only [dot]
    grind

theorem next (h : balance s q a b c d) (m : List Row) :
    balance s q (advance m a) (advance m b) (advance m c) (advance m d) := by
  intro i
  simp only [entry,advance,List.getElem?_map]
  cases m[i]? with
  | none => simp
  | some r => exact row h r

def count (m : List Row) (v : Vector) (last : Row) (n : Nat) := dot last (orbit m v n)

theorem recurrence {m : List Row} {v : Vector}
    (h : check s q v (orbit m v 1) (orbit m v 2) (orbit m v 3) = true)
    (last : Row) (n : Nat) :
    count m v last (n+3) + (s*q)*count m v last n =
      s*count m v last (n+2) + q*count m v last (n+1) := by
  have family (t : Nat) : balance s q (orbit m v t) (orbit m v (t+1))
      (orbit m v (t+2)) (orbit m v (t+3)) := by
    induction t with
    | zero => exact sound h
    | succ t ih => exact next ih m
  exact row (family n) last

theorem formula {f : Nat → Nat} (a : f 0 = 21) (b : f 1 = 25) (c : f 2 = 39)
    (step : ∀ j, f (j+3) + 2*f j = f (j+2) + 2*f (j+1)) (n : Nat) :
    f (2*n) = 18*2^n+3 ∧ f (2*n+1) = 22*2^n+3 := by
  suffices f (2*n) = 18*2^n+3 ∧ f (2*n+1) = 22*2^n+3 ∧ f (2*n+2) = 36*2^n+3 from
    ⟨this.1,this.2.1⟩
  induction n with
  | zero => exact ⟨a,b,c⟩
  | succ n ih =>
    have h := step (2*n)
    have k := step (2*n+1)
    rw [Nat.mul_succ,Nat.pow_succ]
    change f (2*n+4)+2*f (2*n+1) = f (2*n+3)+2*f (2*n+2) at k
    change f (2*n+2) = _ ∧ f (2*n+3) = _ ∧ f (2*n+4) = _
    exact ⟨by omega,by omega,by omega⟩

theorem single (s i e n : Nat) :
    count [[(0,s)]] [i] [(0,e)] n = (e*i)*s^n := by
  have aux (t : Nat) : orbit [[(0,s)]] [i] t = [i*s^t] := by
    induction t with
    | zero => simp [orbit]
    | succ t ih =>
      rw [orbit,ih]
      simp [advance,dot,entry,Nat.pow_succ,Nat.mul_comm s,Nat.mul_assoc]
  rw [count,aux]
  simp [dot,entry,Nat.mul_assoc]

#print axioms recurrence
#print axioms formula
#print axioms single
end DecimalBranch
