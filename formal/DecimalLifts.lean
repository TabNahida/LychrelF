import DecimalPairStep

/-!
A list covering the possible images of a fixed-width mirror sum.
The list depends only on the prescribed opposite sums and center.
An extra extreme pair is allowed at all odd sums for a mixed cut.
-/
namespace DecimalAncestor
open Coded ImagePairs
set_option maxHeartbeats 2000000

def middle : Option D → W
  | none => []
  | some a => [a]

inductive Profile (z : Option D) : List Nat → W → Prop where
  | center : Profile z [] (middle z)
  | shell {q : List Nat} {w : W} (x y : D) (p : Profile z q w) :
      Profile z ((x.val+y.val)::q) (wrap x w y)

def accepts (z : Option D) (s : Cut) : Bool :=
  match z with
  | none => s.hi == s.lo
  | some a => a.val%2 == s.lo

theorem one (a : D) : value [a] = a.val := by simp [value,fromLow]

theorem fits (s : Cut) (z : Option D) : Arrives s (middle z) ↔ accepts z s := by
  have bit := s.bits
  cases z with
  | none =>
    simp only [accepts,beq_iff_eq,middle,Arrives,List.length_nil,List.length_eq_zero_iff]
    simp [mirrorSum,value,fromLow]
    omega
  | some a =>
    simp only [accepts,beq_iff_eq,middle,Arrives,List.length_singleton,Nat.pow_one,one]
    constructor
    · rintro ⟨v,len,u⟩
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
      simp only [mirrorSum,List.reverse_singleton,one] at u
      omega
    · intro h
      let b : D := ⟨(s.hi*10+a.val-s.lo)/2,by omega⟩
      refine ⟨[b],rfl,?_⟩
      simp only [mirrorSum,List.reverse_singleton,one]
      dsimp only [b]
      omega

def dig (n : Nat) : D := ⟨n%10,by omega⟩
def sides (x y : D) (v : List W) := v.map fun w => wrap x w y
def Cut.flip : Cut → Cut
  | .a => .a
  | .b => .b
  | .c => .d
  | .d => .c
def Cut.move : Cut → Cut
  | .a => .c
  | .b => .d
  | .c => .b
  | .d => .a

def bonus (v : Cut → List W) : Cut → List W
  | .c => sides 0 9 (v .c)
  | .d => sides 9 0 (v .d)
  | _ => []

def branch (v : Cut → List W) (q : Nat) (s : Cut) : List W :=
  if q%2 = 0 then sides (dig (q/2)) (dig (q/2)) (v s.flip)
  else sides (dig (q/2+1-s.lo)) (dig (q/2+s.lo)) (v s.move) ++ bonus v s

def cover (z : Option D) : List Nat → Cut → List W
  | [], s => if accepts z s then [middle z] else []
  | q::qs, s => branch (cover z qs) q s

theorem alternatives {s t : Cut} {x y : D} {r : Nat}
    (h : Column s t r x.val y.val) :
    let q := x.val+y.val
    if q%2=0 then t=s.flip ∧ x=dig (q/2) ∧ y=dig (q/2)
    else (t=s.move ∧ x=dig (q/2+1-s.lo) ∧ y=dig (q/2+s.lo)) ∨
      (s=.c ∧ t=.c ∧ x=0 ∧ y=9) ∨ (s=.d ∧ t=.d ∧ x=9 ∧ y=0) := by
  dsimp only
  cases s <;> cases t <;>
    simp only [Cut.hi,Cut.lo,Column,Cut.flip,Cut.move,dig] at * <;>
    split <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or, Fin.ext_iff] <;> omega

theorem includeColumn {s t : Cut} {x y : D} {r : Nat} {w : W} {v : Cut → List W}
    (edge : Column s t r x.val y.val) (mem : w ∈ v t) :
    wrap x w y ∈ branch v (x.val+y.val) s := by
  have a := alternatives edge
  unfold branch
  dsimp only at a
  split <;> rename_i h
  · simp only [h,ite_true] at a
    have e := a.2.1.trans a.2.2.symm
    rw [← a.1,← a.2.1,← e]
    exact List.mem_map.mpr ⟨w,mem,rfl⟩
  · simp only [h,ite_false] at a
    apply List.mem_append.mpr
    rcases a with a|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · left
      rw [← a.1,← a.2.1,← a.2.2]
      exact List.mem_map.mpr ⟨w,mem,rfl⟩
    · right; exact List.mem_map.mpr ⟨w,mem,rfl⟩
    · right; exact List.mem_map.mpr ⟨w,mem,rfl⟩

theorem complete {z : Option D} {qs : List Nat} {w : W} {s : Cut}
    (p : Profile z qs w) (a : Arrives s w) : w ∈ cover z qs s := by
  induction p generalizing s with
  | center => simp [cover,(fits s z).mp a]
  | shell x y p ih =>
    obtain ⟨t,r,edge,rest⟩ := peelStep a
    rw [cover]
    exact includeColumn edge (ih rest)

#print axioms complete
end DecimalAncestor
