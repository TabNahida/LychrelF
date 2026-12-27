import CadenceDivisor

/-! The binomial operator on finite prefixes.  A length g turn multiplies
the generating series by (1 + t X)^g. Only coefficients at or below
the position in question are used. -/
namespace Cadence.Pascal
set_option maxHeartbeats 3000000
abbrev Row := Nat → Int

def prev (x : Row) : Row
  | 0 => 0
  | n+1 => x n

def run (t : Int) (x : Row) : Nat → Row
  | 0 => x
  | k+1 => fun i => run t x k i + t * prev (run t x k) i

variable {t p : Int} {k : Nat}

@[simp] theorem base (t : Int) (x : Row) (k : Nat) : run t x k 0 = x 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run,prev,Int.mul_zero,Int.add_zero,ih]

theorem step (t : Int) (x : Row) (k i : Nat) :
    run t x (k+1) (i+1) = run t x k (i+1) + t * run t x k i := rfl

theorem append (t : Int) (x : Row) (k n : Nat) :
    run t x (k+n) = run t (run t x k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [Nat.add_succ,run,ih]
    rfl

theorem linear (t : Int) (x y : Row) (a b : Int) (k i : Nat) :
    run t (fun j => a*x j + b*y j) k i = a*run t x k i + b*run t y k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [step,step,step,ih,ih]
      grind

/-- Scale the depth-j coefficient by G^j. -/
theorem scale (G t : Int) (x : Row) (k i : Nat) :
    run (G*t) (fun j => G^j*x j) k i = G^i * run t x k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [step,step,ih,ih,Int.pow_succ]
      grind

/-- The coefficient at i+1 after subtracting the identity uses only
input positions through i. -/
theorem transfer (t : Int) (x y : Row) (h : Int) (k i : Nat)
    (agree : ∀ j, j ≤ i → x j = h * y j) :
    run t x k (i+1) - x (i+1) = h * (run t y k (i+1) - y (i+1)) := by
  have small (n : Nat) (j : Nat) (le : j ≤ i) : run t x n j = h * run t y n j := by
    induction n generalizing j with
    | zero => exact agree j le
    | succ n ih =>
      cases j with
      | zero => simpa using agree 0 (Nat.zero_le i)
      | succ j =>
        rw [step,step,ih _ le,ih _ (by omega)]
        grind
  induction k with
  | zero => simp [run]
  | succ n ih =>
    rw [step,step,small n i (Nat.le_refl i)]
    grind

def total (t : Int) (x : Row) (k : Nat) : Nat → Row
 | 0 => fun _ => 0
 | n+1 => fun i => total t x k n i + run t x (k*n) i

theorem telescope (t : Int) (x : Row) (k n i : Nat) :
    run t (total t x k n) k i - total t x k n i =
      run t x (k*n) i - x i := by
  induction n with
  | zero =>
    have z : run t (fun _ => 0) k i = 0 := by
      simpa only [Int.zero_mul,Int.add_zero] using linear t x x 0 0 k i
    simp [total,z,run]
  | succ n ih =>
    have h := linear t (total t x k n) (run t x (k*n)) 1 1 k i
    simp only [Int.one_mul,←append] at h
    rw [total,Nat.mul_succ,h]
    grind

/-- Congruence of the linear term, retaining a divisor c of k. -/
def Near (p t c : Int) (k : Nat) :=
  ∀ (x : Row) i, p*c*t ∣ run t x k i - x i - k*t*prev x i

namespace Near
variable {c : Int}

theorem one : Near p t 1 1 := by
  intro x i
  simp [run]
  exact ⟨0,by omega⟩

theorem constant (t : Int) (x : Row) (k i : Nat) :
    t ∣ run t x k i - x i := by
  induction k with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨a,e⟩ := ih
    rw [run]
    exact ⟨a+prev (run t x n) i, by grind⟩

theorem first (h : Near p t c k) (ht : p ∣ t) (x : Row) (i n : Nat) :
    p*p ∣ run t x (k*n) i - x i - n*(k:Int)*t*prev x i := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨a,e⟩ := h (run t x (k*n)) i
    have prevstep : t ∣ prev (run t x (k*n)) i - prev x i := by
      cases i with
      | zero => simp [prev]
      | succ i => exact constant t x (k*n) i
    obtain ⟨b,u⟩ := prevstep
    obtain ⟨z,hz⟩ := ih
    obtain ⟨v,rfl⟩ := ht
    rw [Nat.mul_succ,append,Int.natCast_succ]
    refine ⟨z+c*v*a+k*v*v*b,?_⟩
    grind

end Near
end Cadence.Pascal
