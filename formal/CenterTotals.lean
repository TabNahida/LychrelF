import CenterWords

/-! Add up the local mask equations without assuming uniform
probabilities or independent digits on the orbit. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def sumAt (ws : List W) (f : Mask → Nat) :=
  (ws.map (fun w => f (state w))).sum

def total (n : Nat) := sumAt (levels n)

theorem plus_eq {f g : Mask → Nat} (ws : List W) :
    sumAt ws (fun m => f m+g m)=sumAt ws f+sumAt ws g := by
  induction ws with
  | nil => simp [sumAt]
  | cons a l ih =>
    simp only [sumAt,List.map_cons,List.sum_cons] at *
    omega

theorem times_eq {f : Mask → Nat} (ws : List W) (k : Nat) :
    sumAt ws (fun m => k*f m)=k*sumAt ws f := by
  induction ws with
  | nil => simp [sumAt]
  | cons a l ih =>
    simp only [sumAt,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add]

theorem replace_eq {f g : Mask → Nat} (ws : List W)
    (eq : ∀ m, regular m=true → f m=g m) : sumAt ws f=sumAt ws g := by
  unfold sumAt
  have h : (fun w => f (state w))=(fun w => g (state w)) :=
    funext fun w => eq _ (ordinary w)
  rw [h]

theorem sum_expand (ws : List W) (f : Mask → Nat) :
    sumAt (ws.flatMap fun w => pairs.map (around w)) f=sumAt ws (next_mass f) := by
  induction ws with
  | nil => simp [sumAt]
  | cons a l ih =>
    rw [List.flatMap_cons]
    simp only [sumAt,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [ih,List.map_map]
    simp only [Function.comp_def,outside,next_mass]

theorem advance (n : Nat) {f g : Mask → Nat}
    (eq : ∀ m, regular m=true → next_mass f m=g m) :
    total (n+2) f=total n g := by
  unfold total
  rw [levels,sum_expand,replace_eq _ eq]

theorem scale (n r : Nat) {f g : Mask → Nat}
    (eq : ∀ m, regular m=true → next_mass f m=r*g m) :
    total (n+2) f=r*total n g := by
  rw [advance n (g:=fun m => r*g m) eq]
  exact times_eq _ _

theorem occupancy (n : Nat) :
    total n degree=total n used+total n diag+total n row+total n col := by
  have h : ∀ m, regular m=true →
      degree m=(fun v => used v+diag v+row v+col v) m := fun _ ok => (update ok).1
  unfold total
  rw [replace_eq _ h,plus_eq,plus_eq,plus_eq]

theorem totals (n : Nat) :
    total (n+2) degree=19*total n degree ∧ total (n+2) diag=10*total n diag ∧
    total (n+2) col=18*total n row ∧ total (n+2) row=9*total n col :=
  ⟨scale n 19 fun _ ok => (update ok).2.1,scale n 10 fun _ ok => (update ok).2.2.1,
    scale n 18 fun _ ok => (update ok).2.2.2.1,scale n 9 fun _ ok => (update ok).2.2.2.2.1⟩

theorem filter_count (ws : List W) (f : Mask → Bool) :
    (ws.filter fun w => f (state w)).length=sumAt ws (fun m => flag (f m)) := by
  induction ws with
  | nil => simp [sumAt]
  | cons a l ih =>
    cases h : f (state a) <;> simp [h,ih,sumAt,flag,Nat.add_comm] at *

def accepted (n : Nat) := (levels n).filter fun w => live (state w)

theorem distinct_accepted (n : Nat) :
    (accepted n).Nodup ∧ ∀ v, v∈accepted n ↔ v.length=n ∧ Supports v := by
  refine ⟨List.Pairwise.filter _ (once n),?_⟩
  intro v
  rw [accepted,List.mem_filter,listed,support (scan_ok _ v (Nat.le_refl _))]
  rfl

theorem amount (n : Nat) : (accepted n).length=total n used :=
  filter_count _ live

#print axioms totals
end DecimalObstruction
