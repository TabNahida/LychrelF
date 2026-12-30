import MarkTail

/-! Charge possible palindrome outputs to mismatches with the specified
    schedule. A mismatch can only be used by windows containing it. -/
namespace DecimalMark
open DecimalStrip (factor O)
set_option maxHeartbeats 1600000

variable {n t i j b k m x u : Nat} {f g l r : Nat → Nat}

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => total f t+f t

theorem inside (h : i<n) : f i≤total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : i=n
    · subst i; omega
    have := ih (by omega)
    omega

theorem sum_le (h : ∀ i, i<n → f i≤g i) : total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih fun t p => h t (by omega)) (h _ (by omega))

theorem add_sum (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    omega

theorem scale (u : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => u*f i) n=u*total f n := by
  induction n with
  | zero => rw [total,total,Nat.mul_zero]
  | succ n ih => simp only [total,ih,Nat.mul_add]

theorem commute (h : Nat → Nat → Nat) (n m : Nat) :
    total (fun j => total (fun i => h i j) n) m =
    total (fun i => total (fun j => h i j) m) n := by
  induction m with
  | zero =>
    simp only [total]
    induction n with
    | zero => rfl
    | succ n ih => rw [total,Nat.add_zero]; exact ih
  | succ m ih =>
    rw [total,ih]
    change _=total (fun i => total (fun j => h i j) m+h i m) n
    rw [add_sum]

theorem interval (f : Nat → Nat) (n j u : Nat) (h : j≤u) :
    total (fun t => f (t+j)) n ≤ total f (n+u) := by
  have a : total (fun t => f (t+j)) n ≤ total f (n+j) := by
    induction n with
    | zero => rw [total];omega
    | succ n ih =>
      simp only [total,Nat.succ_add]
      exact Nat.add_le_add_right ih _
  have c : ∀ s, total f (n+j) ≤ total f (n+j+s) := by
    intro s
    induction s with
    | zero => exact Nat.le_refl _
    | succ s ih => rw [Nat.add_succ,total];omega
  exact Nat.le_trans a (by simpa only [show n+j+(u-j)=n+u by omega] using c (u-j))

def miss (x k i : Nat) := if factor (O x i)=Cycle k i then 0 else 1

def seen (x m : Nat) :=
  if O x (m+1)=Ordinary.rev 10 (O x (m+1)) then 1 else 0

/-- j encodes the position of a defect in a centered window of radius b.
    The added multiple of 53 makes subtraction safe over the naturals. -/
def slot (l r : Nat → Nat) (b d j : Nat) :=
  let p := (d+b+106*b-j)%53
  if b≤j+l p ∧ j≤b+r p then 1 else 0

def price (x k : Nat) (l r : Nat → Nat) (b i j : Nat) :=
  miss x k i*slot l r b ((k+i)%53) j

abbrev Windows (l r : Nat → Nat) (b : Nat) :=
  ∀ p, p<53 → l p≤b ∧ r p≤b ∧ Free p (l p) (r p)

theorem charged (cert : Windows l r b) (pos : 0<x) (t k : Nat) :
    seen x (t+b)≤total (fun j => price x k l r b (t+j) j) (2*b+1) := by
  unfold seen
  split
  next pal =>
    let p := (k+(t+b))%53
    obtain ⟨a,c,h⟩ := cert p (Nat.mod_lt _ (by decide))
    obtain ⟨i,z,v,e⟩ := defect h pos (m:=t+b) (k:=k) (by omega) rfl pal
    apply Nat.le_trans _ (inside (i:=i-t) (n:=2*b+1) (by omega))
    have eq : ((k+i)%53+b+106*b-(i-t))%53=p := by unfold p; omega
    change 1 ≤ price x k l r b (t+(i-t)) (i-t)
    rw [show t+(i-t)=i by omega]
    simp only [price,miss,e,ite_false,slot,eq,Nat.one_mul]
    split <;> omega
  next => omega

theorem bound_visits (cert : Windows l r b) (pos : 0<x)
    (maxCost : ∀ d, d<53 → total (slot l r b d) (2*b+1)≤u) (k n : Nat) :
    total (fun t => seen x (t+b)) n ≤ u*total (miss x k) (n+2*b) := by
  let h := price x k l r b
  apply Nat.le_trans (sum_le fun t _ => charged cert pos t k)
  change total (fun t => total (fun j => h (t+j) j) (2*b+1)) n ≤ _
  rw [←commute (fun t j => h (t+j) j)]
  apply Nat.le_trans (sum_le fun j hj => interval (fun i => h i j) n j (2*b) (by omega))
  rw [commute h,←scale]
  apply sum_le
  intro i _
  change total (fun j => miss x k i*slot l r b ((k+i)%53) j) (2*b+1) ≤ _
  rw [scale,Nat.mul_comm u]
  exact Nat.mul_le_mul_left _ (maxCost _ (Nat.mod_lt _ (by decide)))

end DecimalMark
