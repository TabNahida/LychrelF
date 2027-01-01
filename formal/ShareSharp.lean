import ShareBound

/-! Sharpness. All remaining sums are one and the middle digit
alternates. Six nodes suffice to realize the Fibonacci bound. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def onesAt (k : Nat) := List.replicate k 1
def digit (k : Nat) : D := ⟨k%2,by omega⟩
def low (k : Nat) := visits (flank (onesAt k) [[digit k]])
def top (k : Nat) := visits (flank (onesAt k) [[digit (k+1)]])

theorem lower (k : Nat) (i : Node) :
    low (k+1) i=((choices i 1).map (top k)).sum := by
  rw [low,onesAt,List.replicate_succ,next_row]
  rfl

theorem upper (k : Nat) (i : Node) :
    top (k+1) i=((choices i 1).map (low k)).sum := by
  have d : digit (k+1+1)=digit k := Fin.ext (by change (k+1+1)%2=k%2;omega)
  rw [top,onesAt,List.replicate_succ,next_row,d]
  rfl

theorem six (k : Nat) :
    low k (0,.a)=fib (k+2) ∧ low k (1,.d)=fib (k+2) ∧ low k (0,.b)=fib (k+1) ∧
    top k (1,.a)=fib (k+1) ∧ top k (0,.c)=fib (k+2) ∧ top k (1,.b)=fib (k+2) := by
  have step :
      choices (0,.a) 1=[(1,.a),(0,.c)] ∧ choices (1,.d) 1=[(1,.a),(0,.c)] ∧
      choices (0,.b) 1=[(1,.b)] ∧ choices (1,.a) 1=[(0,.a)] ∧
      choices (0,.c) 1=[(1,.d),(0,.b)] ∧ choices (1,.b) 1=[(1,.d),(0,.b)] := by
    decide +kernel
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨p,r,s,t,u,v⟩ := step
    have e : fib (k+1+2)=fib (k+1)+fib (k+2) := fibStep _
    simp only [lower,upper,p,r,s,t,u,v,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,ih.2.2.2.2.1,ih.2.2.2.2.2,e]
    simp [Nat.add_comm]

theorem ways_ones (k : Nat) : DecimalMiddle.ways (onesAt k)=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : onesAt (k+1)=1::onesAt k := List.replicate_succ
    rw [e,DecimalMiddle.ways,ih,Nat.pow_succ,Nat.mul_comm]
    have : (tiles 1).length=2 := by decide +kernel
    rw [this]

theorem sharp (k : Nat) :
    (family 1 (onesAt k) [digit (k+1)]).length=2^k ∧
    (nonroots 1 (onesAt k) [digit (k+1)]).length=fib (k+2) := by
  constructor
  · have h : (firstPairs 1).length=1 := by decide +kernel
    rw [family_size,h,ways_ones,Nat.one_mul]
  · have f : either 1=smaller := by funext w; simp [either,same]
    rw [nonroots,f]
    have e := short_at 0 (onesAt k) [digit (k+1)]
    exact e.trans (six k).2.2.2.2.1

theorem two_twos (k : Nat) :
    (family 2 (2::onesAt k) [digit k]).length=6*2^k ∧
    fib (k+3)≤(nonroots 2 (2::onesAt k) [digit k]).length := by
  constructor
  · have h : (firstPairs 2).length=2 := by decide +kernel
    have p : (tiles 2).length=3 := by decide +kernel
    rw [family_size,h,DecimalMiddle.ways,p,ways_ones,←Nat.mul_assoc]
  · have e := short_at 1 (2::onesAt k) [digit k]
    have step : choices (1,.c) 2=[(1,.d),(0,.b)] := by decide +kernel
    have hit : (short 2 (2::onesAt k) [digit k]).length=fib (k+3) := by
      change (short 2 _ _).length=visits _ (1,.c) at e
      rw [e,next_row,step]
      have a : low k (1,.d)=fib (k+2) := (six k).2.1
      have b : low k (0,.b)=fib (k+1) := (six k).2.2.1
      change low k (1,.d)+(low k (0,.b)+0)=_
      rw [a,b,Nat.add_zero,Nat.add_comm]
      exact (fibStep _).symm
    rw [←hit]
    have d : (short 2 (2::onesAt k) [digit k]).Nodup :=
      List.Pairwise.filter _ (family_distinct _ _ _)
    apply d.length_le_of_subset
    intro w h
    obtain ⟨p,f⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨p,(Bool.or_eq_true _ _).mpr (.inr f)⟩

#print axioms sharp
#print axioms two_twos
end DecimalShare
