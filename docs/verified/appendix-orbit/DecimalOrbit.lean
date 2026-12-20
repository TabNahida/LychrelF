import DecimalCharge

/-! Apply the three-pair estimate to arbitrary decimal integer orbits.
    No periodicity, palindrome hypothesis or interior structure is needed. -/
namespace FourPhase
namespace Orbit
open Coded Ordinary

def size (n : Nat) := (dec n).length
theorem width (n : Nat) : Ordinary.width 10 n = size n := width_eq (by decide) n

theorem monotone {m n : Nat} (le : m ≤ n) : size m ≤ size n := by
  rw [←width,←width]
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases e : m = 0
    · rw [e,Ordinary.width,dite_eq_right (by omega)]
      omega
    have expand (a : Nat) (lt : 0 < a) : Ordinary.width 10 a = Ordinary.width 10 (a/10)+1 := by
      rw [Ordinary.width,dite_eq_left (by omega)]
    rw [expand m (by omega),expand n (by omega)]
    have := ih (n/10) (by omega) (show m/10 ≤ n/10 by omega)
    omega

theorem cap {n k : Nat} (h : n < 10^k) : size n ≤ k := by
  rw [←width]
  induction k generalizing n with
  | zero =>
    rw [Ordinary.width,dite_eq_right (by simp at h; omega)]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Ordinary.width]
    split
    · rw [Nat.pow_succ] at h
      have := ih (n:=n/10) (by omega)
      omega
    · omega

theorem size_step (n : Nat) : size n ≤ size (next n) ∧ size (next n) ≤ size n + 1 := by
  refine ⟨monotone (by unfold next; omega),cap ?_⟩
  have a : n < 10^(size n) := by
    have v := EndpointGrowth.word_bound (by decide) (dec n).reverse
    rw [value,List.reverse_reverse,List.length_reverse] at v
    rw [show fromLow (dec n) = n from (EndpointGrowth.standard_form (by decide) n).1] at v
    exact v
  have b : Ordinary.rev 10 n < 10^(size n) := by
    rw [Ordinary.reversal (by decide)]
    exact EndpointGrowth.word_bound (by decide) _
  rw [Nat.pow_succ]
  unfold next
  omega

def x (n j : Nat) := atPos (dec n) j
def y (n j : Nat) := atPos (dec n).reverse j
def h (n j : Nat) := carry (dec n) (size n-j)
def δ (n : Nat) := size (next n) - size n
def view (n : Nat) := Triple.read (x n) (y n)
variable {n : Nat}

theorem leading (pos : 0 < n) : 0 < y n 0 := by
  have a := (EndpointGrowth.standard_form (b:=10) (by decide) n).2 pos
  have b (w : Decimal) : atPos w 0 = lead w := by cases w <;> rfl
  unfold y
  rwa [b]

theorem high (j : Nat) (len : j < size n) :
    x n j + y n j + h n (j+1) = 10*h n j + y (next n) (j+δ n) := by
  have big := (size_step n).1
  have step : size (next n) = size n + δ n := by unfold δ; omega
  unfold x y h size at *
  rw [reflected _ len,reflected _ (by omega)]
  let a := (dec n).length-1-j
  have eq := column n a
  have ax : a+j+1 = (dec n).length := by unfold a; omega
  rw [reflected _ (by omega),show (dec n).length-1-a = j by omega] at eq
  rw [show (dec (next n)).length-1-(j+δ n) = a by omega,
      show (dec n).length-(j+1) = a by omega,show (dec n).length-j = a+1 by omega,
      Nat.add_comm (atPos (dec n) j)]
  exact eq

theorem actual (a : 100 ≤ n) :
    (view n).inc (h n 3) = δ n ∧ (view n).move (h n 3) = view (next n) := by
  have len : 3 ≤ size n := Nat.le_trans (show 3 ≤ size 100 by rw [←width]; simp [Ordinary.width]) (monotone a)
  have d := size_step n
  have b := terminal n (δ:=δ n) (by unfold δ; omega)
    (show size (next n) = size n + δ n by unfold δ; omega)
    (leading (by unfold next; omega))
  have top : h n 0 = δ n := b.1
  have br := Triple.bridge (x:=x n) (y:=y n) (u:=x (next n)) (v:=y (next n))
    (h:=h n) (c:=carry (dec n)) (fun _ => bit_bound _ _) rfl (fun _ => ⟨small _ _,small _ _⟩)
    (fun j _ => column n j) (fun j hj => by rw [top]; exact high j (by omega))
    (fun h => b.2 (by omega))
  rw [top] at br
  exact br

def cost (n : Nat) := Triple.toll (view n) (view (next n))

theorem charge (a : 100 ≤ n) :
    (view n).price ≤ 110 ∧ cost n + 70*δ n + (view (next n)).price ≤ 35+(view n).price := by
  have good : (view n).Good := Triple.good (fun _ => ⟨small _ _,small _ _⟩) (leading (by omega))
  have k := Triple.charge good (show h n 3 ≤ 1 from bit_bound _ _)
  rw [(actual a).1,(actual a).2] at k
  exact k

def misses (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => misses n k + cost (orbit 10 n k)

theorem big (a : 100 ≤ n) (t : Nat) : 100 ≤ orbit 10 n t := by
  induction t with
  | zero => exact a
  | succ t ih => rw [orbit]; omega

theorem estimate (a : 100 ≤ n) (t : Nat) :
    misses n t + 70*size (orbit 10 n t) + (view (orbit 10 n t)).price ≤
      35*t + 70*size n + (view n).price := by
  induction t with
  | zero => simp [misses,orbit]
  | succ t ih =>
    have v := (charge (big a t)).2
    unfold δ at v
    rw [misses,show orbit 10 n (t+1) = next (orbit 10 n t) by rfl]
    omega

/-- With g new digits in t steps, at most 35(t-2g)+110 edges can lie
    outside the distinguished 8-cycle, starting from any n >= 100. -/
theorem arbitrary (a : 100 ≤ n) (t : Nat) :
    misses n t + 70*Ordinary.width 10 (orbit 10 n t) ≤
      35*t + 70*Ordinary.width 10 n + 110 := by
  have := estimate a t
  have := (charge a).1
  rw [width,width]
  omega

#print axioms FourPhase.Orbit.size_step
#print axioms FourPhase.Orbit.actual
#print axioms FourPhase.Orbit.estimate
#print axioms FourPhase.Orbit.arbitrary
end Orbit
end FourPhase
