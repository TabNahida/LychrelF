import MomentTensor

/-! The four carries for an equally long parent. Integer certificate for all 64 triples. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

set_option maxHeartbeats 140000000

def code (s : Cut) := 2*s.hi+s.lo

def flat : Move := fun j q =>
  if q%2=0 then
    match j with
    | 0 => [0]
    | 1 => if q=0 then [] else [2]
    | 2 => if q=18 then [] else [1]
    | _ => [3]
  else
    match j with
    | 0 => [2]
    | 1 => if q=9 then [0,1] else [0]
    | 2 => if q=9 then [2,3] else [3]
    | _ => [1]

theorem flat_eq (h : q≤18) (s : Cut) : (edges q s).map code=flat (code s) q := by
  have check : [.a,.b,.c,.d].all (fun t =>
      alphabet.all fun r => (edges r t).map code==flat (code t) r)=true := by decide +kernel
  have t : s∈[Cut.a,.b,.c,.d] := by cases s <;> simp
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp check s t)
    q (List.mem_range.mpr (by omega)))

def validFlat (u : Triple) :=
  decide (u.1<4 ∧ u.2.1<4 ∧ u.2.2<4)

def weightFlat : Triple → Nat
  | (a,b,c) =>
    if a=b ∧ b=c then (if a=0 ∨ a=3 then 17 else 9)
    else if (a=0 ∨ a=3) ∧ (b=0 ∨ b=3) ∧ (c=0 ∨ c=3) then 2 else 1

theorem member_cart {xs ys zs : List Nat} (a : i∈xs) (b : j∈ys) (c : k∈zs) :
    (i,j,k)∈cart xs ys zs :=
  List.mem_flatMap.mpr ⟨i,a,List.mem_flatMap.mpr ⟨j,b,List.mem_map.mpr ⟨k,c,rfl⟩⟩⟩

theorem flat_test : verified flat validFlat weightFlat := by
  let r := List.range 4
  have t : (cart r r r).all (valid flat validFlat weightFlat)=true := by decide +kernel
  rintro ⟨i,j,k⟩ h
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  exact List.all_eq_true.mp t (i,j,k) (member_cart (List.mem_range.mpr a)
    (List.mem_range.mpr b) (List.mem_range.mpr c))

theorem bound_flat (s : Cut) (n : Nat) :
    add (profiles n) (fun qs => bill qs * paths flat qs (code s)^3) ≤ charge^n * 17 := by
  refine Nat.le_trans (cubic flat_test _ _ ?_) (Nat.mul_le_mul_left _ ?_) <;> cases s <;> decide

#print axioms bound_flat
end DecimalMoment
