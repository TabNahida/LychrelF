import DecimalRoots

/-! Elementary sums over finite intervals, for counting marked cells in
a rectangle without choosing an ordering of the pairs of coordinates. -/
namespace DecimalCrowds
open scoped Classical
variable {a b n m k : Nat} {f g : Nat → Nat} {p q : Nat → Prop}

def acc : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | i+1, w => acc i w + w i

@[simp] theorem acc_zero (w : Nat → Nat) : acc 0 w = 0 := rfl
theorem acc_next (w : Nat → Nat) (i : Nat) : acc (i+1) w = acc i w + w i := rfl

theorem acc_le (h : ∀ i, i<n → f i ≤ g i) : acc n f ≤ acc n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih fun i u => h i (by omega)) (h n (by omega))

theorem acc_const (n v : Nat) : acc n (fun _ => v) = n*v := by
  induction n with
  | zero => simp
  | succ n ih => rw [acc_next,ih,Nat.succ_mul]

theorem acc_add (n : Nat) (f g : Nat → Nat) :
    acc n (fun i => f i + g i) = acc n f + acc n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [acc_next,ih,acc_next,acc_next]; omega

theorem acc_mul (n a : Nat) (f : Nat → Nat) :
    acc n (fun i => a * f i) = a * acc n f := by
  induction n with
  | zero => simp
  | succ n ih => rw [acc_next,ih,acc_next,Nat.mul_add]

theorem acc_swap (n m : Nat) (v : Nat → Nat → Nat) :
    acc n (fun i => acc m (v i)) = acc m (fun j => acc n (fun i => v i j)) := by
  induction n with
  | zero =>
    change 0 = acc m (fun _ => 0)
    rw [acc_const,Nat.mul_zero]
  | succ n ih =>
    rw [acc_next,ih]
    exact (acc_add m (fun j => acc n (fun i => v i j)) (v n)).symm

noncomputable def mark (p : Prop) := if p then 1 else 0
noncomputable def tally (n : Nat) (p : Nat → Prop) := acc n (fun i => mark (p i))

theorem yes {P : Prop} (h : P) : mark P = 1 := by simp [mark,h]
theorem no {P : Prop} (h : ¬ P) : mark P = 0 := by simp [mark,h]
theorem unit (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> omega

@[simp] theorem empty (p : Nat → Prop) : tally 0 p = 0 := rfl
theorem addone (n : Nat) (p : Nat → Prop) :
    tally (n+1) p = tally n p + mark (p n) := rfl

theorem enlarge (h : ∀ i, i<n → p i → q i) : tally n p ≤ tally n q := by
  apply acc_le
  intro i hi
  by_cases z : p i
  · rw [yes z,yes (h i hi z)]; omega
  · rw [no z]; omega

theorem more (p : Nat → Prop) (le : a ≤ b) : tally a p ≤ tally b p := by
  induction b with
  | zero => rw [show a=0 by omega]; omega
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]; omega
    · have := ih (by omega)
      rw [addone b]; omega

theorem segment (p : Nat → Prop) (le : a ≤ b) :
    tally b p + a ≤ tally a p + b := by
  induction b with
  | zero => rw [show a=0 by omega]; omega
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]; omega
    · have := ih (by omega)
      rw [addone b]
      have := unit (p b)
      omega

theorem away (le : a ≤ b) (gap : ∀ i, a ≤ i → i<b → ¬ p i) :
    tally b p = tally a p := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]
    · rw [addone b,no (gap b (by omega) (by omega)),Nat.add_zero]
      exact ih (by omega) (fun i u v => gap i u (by omega))

theorem filled (le : a ≤ b) (on : ∀ i, a ≤ i → i<b → p i) :
    tally b p + a = tally a p + b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]
    · have := ih (by omega) (fun i u v => on i u (by omega))
      rw [addone b,yes (on b (by omega) (by omega))]
      omega

theorem offset (h : ∀ i, i<n → p i → k≤i ∧ q (i-k)) : tally n p ≤ tally n q := by
  suffices s : tally n p ≤ tally (n-k) q from Nat.le_trans s (more _ (by omega))
  induction n with
  | zero => simp
  | succ n ih =>
    have z := ih fun i hi => h i (by omega)
    rw [addone n]
    by_cases e : p n
    · obtain ⟨u,v⟩ := h n (by omega) e
      rw [show n+1-k=n-k+1 by omega, addone,yes e,yes v]; omega
    · rw [no e, Nat.add_zero]
      exact Nat.le_trans z (more _ (by omega))

noncomputable def area (t n : Nat) (p : Nat → Nat → Prop) :=
  acc t (fun s => tally n (p s))

theorem transpose (t n : Nat) (p : Nat → Nat → Prop) :
    area t n p = acc n (fun i => tally t (fun s => p s i)) :=
  acc_swap t n (fun s i => mark (p s i))

theorem increasing {t : Nat} {P Q : Nat → Nat → Prop}
    (h : ∀ s, s<t → ∀ i, i<n → P s i → Q s i) : area t n P ≤ area t n Q :=
  acc_le fun s st => enlarge (h s st)

end DecimalCrowds
