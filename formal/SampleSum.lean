import SampleRow

/-! Finite sums for equally likely gap labels and iid types. By allowing
a list to repeat a type, the permutation argument also covers every
rational distribution. -/
namespace DecimalSample

variable {α β : Type}

def sumAt (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem sumAt_plus (l : List α) (f g : α → Nat) :
    sumAt l (fun x => f x + g x) = sumAt l f + sumAt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAt,List.map_cons,List.sum_cons] at *
    omega

theorem sumAt_const (l : List α) (k : Nat) :
    sumAt l (fun _ => k) = l.length*k := by
  induction l with
  | nil => simp [sumAt]
  | cons x xs ih =>
    simp only [sumAt,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem sumAt_times (l : List α) (k : Nat) (f : α → Nat) :
    sumAt l (fun x => k*f x) = k*sumAt l f := by
  induction l with
  | nil => simp [sumAt]
  | cons x xs ih =>
    simp only [sumAt,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem sumAt_le (l : List α) {f g : α → Nat} (q : ∀ x, f x ≤ g x) :
    sumAt l f ≤ sumAt l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (q x) ih

theorem sumAt_flip (l : List α) (m : List β) (f : α → β → Nat) :
    sumAt l (fun i => sumAt m (f i)) = sumAt m (fun j => sumAt l (fun i => f i j)) := by
  induction l with
  | nil =>
    change 0 = sumAt m (fun _ => 0)
    simp [sumAt_const]
  | cons a xs ih =>
    change sumAt m (f a) + sumAt xs (fun i => sumAt m (f i)) =
      sumAt m (fun j => f a j + sumAt xs (fun i => f i j))
    rw [sumAt_plus,ih]

def three (l : List α) (f : α → α → α → Nat) :=
  sumAt l (fun a => sumAt l (fun b => sumAt l (f a b)))

theorem swap_first (l : List α) (f : α → α → α → Nat) :
    three l (fun a b c => f b a c) = three l f :=
  sumAt_flip l l (fun i j => sumAt l (f j i))

theorem swap_last (l : List α) (f : α → α → α → Nat) :
    three l (fun a b c => f a c b) = three l f := by
  unfold three
  apply congrArg (sumAt l)
  funext a
  exact (sumAt_flip _ _ (f a)).symm

theorem three_plus (l : List α) (f g : α → α → α → Nat) :
    three l (fun i j k => f i j k + g i j k) = three l f + three l g := by
  simp only [three,sumAt_plus]

theorem iid_three (l : List α) (f : α → α → α → Nat) (bound : Nat)
    (cap : ∀ a b c, f a b c+f b a c+f a c b+f b c a+f c a b+f c b a ≤ 6*bound) :
    three l f ≤ l.length^3*bound := by
  have limit :
      three l (fun a b c => f a b c+f b a c+f a c b+f b c a+f c a b+f c b a)
        ≤ three l (fun _ _ _ => 6*bound) :=
    sumAt_le _ fun a => sumAt_le _ fun b => sumAt_le _ (cap a b)
  have u : three l (fun a b c => f b c a) = three l f :=
    (swap_first l (fun a b c => f a c b)).trans (swap_last l f)
  have v : three l (fun a b c => f c a b) = three l f :=
    (swap_last l (fun a b c => f b a c)).trans (swap_first l f)
  have w : three l (fun a b c => f c b a) = three l f :=
    (swap_first l (fun a b c => f c a b)).trans v
  have constant : three l (fun _ _ _ => 6*bound) = 6*(l.length^3*bound) := by
    simp only [three,sumAt_const,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  rw [constant,three_plus,three_plus,three_plus,three_plus,three_plus,
    swap_first l f,swap_last l f,u,v,w] at limit
  omega

end DecimalSample
