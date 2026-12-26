import MarkerCount

/-!
A sliding estimate. If P has S occurrences among the B^w letters of
a block, the fraction avoiding P in w-1+i letters is at most
(1-S/B^w)^i. Express every inequality without division.
-/
namespace Marker.Count
variable {α : Type} (A : List α) (w : Nat) (P : List α → Bool)

theorem one (n : Nat) : avoid A w P (n+1) ≤ A.length * avoid A w P n := by
  have le (m : Nat) (f g : List α → Nat) (h : ∀ l, f l ≤ g l) :
      total A m f ≤ total A m g := by
    induction m generalizing f g with
    | zero => exact h []
    | succ m ih =>
      rw [total,total]
      have sums (xs : List α) :
          (xs.map fun x => total A m (fun l => f (x::l))).sum ≤
          (xs.map fun x => total A m (fun l => g (x::l))).sum := by
        induction xs with
        | nil => exact Nat.le_refl _
        | cons x xs d =>
          rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
          exact Nat.add_le_add (ih _ _ (fun l => h (x::l))) d
      exact sums A
  have c : total A (n+1) (fun l => unit (clean w P l.tail)) = A.length * avoid A w P n := by
    simp only [total,List.tail_cons,avoid,constSum]
  rw [←c]
  apply le
  intro l
  cases l with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    cases q : hits w P (x::xs) <;> simp only [clean,q,Bool.not_true,Bool.not_false,
      Bool.false_and,Bool.true_and,List.tail_cons] <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem many (n m : Nat) : avoid A w P (n+m) ≤ A.length^m * avoid A w P n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (one A w P _) (Nat.mul_le_mul_left _ ih)

def block := total A w (fun l => unit (P l))

theorem step {w : Nat} (pos : 0 < w) (sep : Separate w P) (n : Nat) :
    A.length^w * avoid A w P (w-1+n+1) ≤
      A.length * ((A.length^w - block A w P)*avoid A w P (w-1+n)) := by
  have cut : w-1+n+1-w = n := by omega
  have q := recurrence A P pos sep (w-1+n) (by omega)
  rw [cut] at q
  change avoid A w P (w-1+n+1) + block A w P*avoid A w P n = _ at q
  have d := many A w P n (w-1)
  rw [Nat.add_comm] at d
  rw [Nat.sub_mul,Nat.mul_sub]
  have v := Nat.mul_le_mul_left (A.length*block A w P) d
  rw [Nat.mul_assoc,Nat.mul_assoc A.length (block A w P) _,
      Nat.mul_left_comm (block A w P) (A.length^(w-1)),←Nat.mul_assoc A.length (A.length^(w-1)),
      ←Nat.pow_succ',show (w-1).succ = w by omega] at v
  have h := congrArg (A.length^w * ·) q
  rw [Nat.mul_add,Nat.mul_left_comm (A.length^w) A.length] at h
  omega

theorem sliding {w : Nat} (pos : 0 < w) (sep : Separate w P) (i : Nat) :
    (A.length ^ w)^i * avoid A w P (w-1+i) ≤
      A.length^(w-1+i) * (A.length^w - block A w P)^i := by
  induction i with
  | zero =>
    have d := many A w P 0 (w-1)
    simpa [avoid,total,unit,clean] using d
  | succ i ih =>
    let B := A.length
    let C := B^w-block A w P
    rw [Nat.pow_succ (B^w),←Nat.add_assoc, Nat.pow_succ B (w-1+i),Nat.pow_succ C,
      Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (step A P pos sep i))
    have h := Nat.mul_le_mul_left (B*C) ih
    change (B^w)^i * (B * (C * avoid A w P (w-1+i))) ≤ B^(w-1+i) * B * (C^i * C)
    rw [Nat.mul_left_comm,Nat.mul_left_comm _ C,←Nat.mul_assoc B,
      show B^(w-1+i) * B * (C^i * C) = B*C * (B^(w-1+i) * C^i) by ac_rfl]
    exact h

#print axioms Marker.Count.sliding
end Marker.Count
