import ShareLower

/-! Elementary finite sums used by the three-copy calculation. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {α β : Type}

def add (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem add_eq {xs : List α} {f g : α → Nat} (h : ∀ x∈xs, f x=g x) :
    add xs f = add xs g := congrArg List.sum (List.map_congr_left h)

theorem add_le {xs : List α} {f g : α → Nat} (h : ∀ x∈xs, f x≤g x) :
    add xs f ≤ add xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    exact Nat.add_le_add (h _ (.head _)) (ih (fun a i => h a (.tail _ i)))

theorem add_const (xs : List α) (n : Nat) : add xs (fun _ => n)=xs.length*n := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,← ih,Nat.add_comm]
    rfl

theorem add_map (f : α → β) (xs : List α) (g : β → Nat) :
    add (xs.map f) g = add xs (fun x => g (f x)) := by simp [add,Function.comp_def]

theorem add_sum (xs : List α) (f g : α → Nat) :
    add xs (fun x => f x+g x) = add xs f+add xs g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold add at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem left (xs : List α) (f : α → Nat) (m : Nat) :
    add xs (fun x => m*f x)=m*add xs f := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih =>
    unfold add at *
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem right (xs : List α) (f : α → Nat) (m : Nat) :
    add xs (fun x => f x*m)=add xs f*m := by
  simp only [Nat.mul_comm _ m,left]

theorem nest (xs : List α) (f : α → List β) (g : β → Nat) :
    add (xs.flatMap f) g = add xs (fun a => add (f a) g) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold add at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    add xs (fun x => add ys (f x)) = add ys (fun y => add xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = add ys (fun _ => 0)
    rw [add_const,Nat.mul_zero]
  | cons x xs ih =>
    change add ys (f x) + add xs (fun x => add ys (f x)) =
      add ys (fun y => f x y+add xs (fun x => f x y))
    rw [add_sum,ih]

def alphabet := List.range 19
def fee (q : Nat) := (2520 / min (q+1) (19-q))^2
def unitCost := 6350400
def charge := 17463600

def profiles : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun q => (profiles n).map (q::·)

def bill : List Nat → Nat
  | [] => 1
  | q::qs => fee q * bill qs

theorem listed (h : qs∈profiles n) : legal qs ∧ qs.length=n := by
  induction n generalizing qs with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    simp [legal]
  | succ n ih =>
    obtain ⟨q,r,d⟩ := List.mem_flatMap.mp h
    obtain ⟨t,e,rfl⟩ := List.mem_map.mp d
    obtain ⟨good,l⟩ := ih e
    exact ⟨fun x i => by
        rcases List.mem_cons.mp i with a|a
        · subst x;have := List.mem_range.mp r;omega
        exact good _ a,
      by simp [l]⟩

theorem step_fee (l : q≤18) : fee q * (tiles q).length^2 = unitCost := by
  rw [(local_edges q l).1]
  have h : alphabet.all (fun q => fee q * (min (q+1) (19-q))^2 == unitCost)=true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h q (List.mem_range.mpr (by omega)))

theorem paid (h : legal qs) :
    bill qs * DecimalMiddle.ways qs^2 = unitCost^qs.length := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    obtain ⟨s,t⟩ := split_valid h
    rw [bill,DecimalMiddle.ways,Nat.mul_pow,List.length_cons,Nat.pow_succ unitCost,← ih t,← step_fee s]
    ac_rfl

#print axioms paid
end DecimalMoment
