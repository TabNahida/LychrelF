import Std

/-!
Count strings that avoid a set of equal-length patterns. Two occurrences
cannot overlap. All arithmetic is on natural numbers and the alphabet
can list a symbol several times to assign integer multiplicities.
-/
namespace Marker.Count
variable {α : Type}

def total (A : List α) : Nat → (List α → Nat) → Nat
  | 0, f => f []
  | n+1, f => (A.map fun x => total A n (fun xs => f (x::xs))).sum

theorem addSum {f g : α → Nat} (A : List α) :
    (A.map (fun x => f x+g x)).sum = (A.map f).sum+(A.map g).sum := by
  induction A with
  | nil => rfl
  | cons x A ih => rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.sum_cons,List.sum_cons,ih]; omega

theorem mulSum {f : α → Nat} (A : List α) (c : Nat) :
    (A.map (fun x => f x*c)).sum = (A.map f).sum*c := by
  induction A with
  | nil => simp
  | cons x A ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.add_mul]

theorem constSum (A : List α) (c : Nat) : (A.map (fun _ => c)).sum = A.length*c := by
  induction A with
  | nil => simp
  | cons x A ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

variable (A : List α)
theorem add (n : Nat) (f g : List α → Nat) :
    total A n (fun l => f l+g l) = total A n f+total A n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,←addSum]
    congr 1
    exact List.map_congr_left (fun x _ => ih (fun w => f (x::w)) (fun w => g (x::w)))

theorem mul (n : Nat) (f : List α → Nat) (c : Nat) :
    total A n (fun l => f l*c) = total A n f*c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total,total,←mulSum]
    congr 1
    exact List.map_congr_left (fun x _ => ih (fun w => f (x::w)))

theorem ext (n : Nat) (f g : List α → Nat) (h : ∀ l, l.length = n → f l = g l) :
    total A n f = total A n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [total,total]
    congr 1
    apply List.map_congr_left
    exact fun x _ => ih _ _ (fun w hw => h (x::w) (by simp [hw]))

theorem split (n m : Nat) (f : List α → Nat) :
    total A (n+m) f = total A n (fun x => total A m (fun y => f (x++y))) := by
  induction n generalizing f with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_add,total,total]
    congr 1
    exact List.map_congr_left (fun x _ => ih (fun l => f (x::l)))

variable (w : Nat) (P : List α → Bool)
def hits (l : List α) := decide (w ≤ l.length) && P (l.take w)
def clean : List α → Bool
  | [] => true
  | x::xs => !(hits w P (x::xs)) && clean xs

def unit (x : Bool) : Nat := if x then 1 else 0
def avoid (n : Nat) := total A n (fun l => unit (clean w P l))

def Separate := ∀ l, hits w P l = true → ∀ j, 0 < j → j < w → hits w P (l.drop j) = false

theorem skip {w : Nat} (pos : 0 < w) (sep : Separate w P)
    {l : List α} (hit : hits w P l = true) :
    clean w P l.tail = clean w P (l.drop w) := by
  have len : w ≤ l.length := by unfold hits at hit; simp only [Bool.and_eq_true,decide_eq_true_eq] at hit; exact hit.1
  have same (k : Nat) (h : k < w) :
      clean w P (l.drop 1) = clean w P (l.drop (k+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (by omega)]
      have no := sep l hit (k+1) (by omega) h
      have large : 0 < (l.drop (k+1)).length := by rw [List.length_drop]; omega
      have shift : l.drop (k+1+1) = (l.drop (k+1)).drop 1 := List.drop_drop.symm
      rw [shift]
      cases e : l.drop (k+1) with
      | nil => rw [e] at large; simp at large
      | cons x xs => rw [e] at no; simp [clean,no]
  simpa [Nat.sub_add_cancel pos] using same (w-1) (by omega)

theorem identity {w : Nat} (pos : 0 < w) (sep : Separate w P)
    (l : List α) (d : 0 < l.length) :
    unit (clean w P l) + unit (hits w P l)*unit (clean w P (l.drop w)) =
    unit (clean w P l.tail) := by
  cases l with
  | nil => simp at d
  | cons x xs =>
    cases eq : hits w P (x::xs) with
    | false => simp [clean,eq,unit]; rfl
    | true =>
      have := skip P pos sep eq
      simp only [List.tail_cons] at this
      simp [clean,eq,unit,this]

theorem recurrence {w : Nat} (pos : 0 < w) (sep : Separate w P)
    (n : Nat) (fit : w ≤ n+1) :
    avoid A w P (n+1) + total A w (fun l => unit (P l))*avoid A w P (n+1-w) =
    A.length*avoid A w P n := by
  let F := fun l => unit (hits w P l)*unit (clean w P (l.drop w))
  have term : total A (n+1) F = total A w (fun l => unit (P l))*avoid A w P (n+1-w) := by
    conv => lhs; arg 2; rw [← Nat.add_sub_of_le fit]
    rw [split,←mul]
    apply ext
    intro u hu
    unfold avoid
    rw [Nat.mul_comm,←mul]
    apply ext
    intro v hv
    have cut : (u++v).take w = u := by rw [←hu,List.take_left]
    have endp : (u++v).drop w = v := by rw [←hu,List.drop_left]
    simp [F,hits,cut,endp,hu,Nat.mul_comm]
  rw [←term,avoid,←add]
  have z : total A (n+1) (fun l => unit (clean w P l.tail)) = A.length*avoid A w P n := by
    simp only [total,List.tail_cons,avoid,constSum]
  rw [←z]
  apply ext
  exact fun l h => identity P pos sep l (by omega)

#print axioms Marker.Count.recurrence
end Marker.Count
