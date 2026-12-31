import DeficitEnds

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

variable {l : Nat}

theorem PaidTwice.taxWithin (s : PaidTwice x d l) (hj : j≤d) :
    tax (O x j)=if j=0 ∨ j=d then 1 else 0 := by
  split
  · rename_i h
    rcases h with q|q
    · rw [q]
      exact s.first
    · rw [q]
      exact s.second
  · have h := monotone x (show j+1≤d by omega)
    rw [last,s.chop.1] at h
    have t := monotone x (show 1≤j by omega)
    change tax x+0≤_ at t
    rw [s.first] at t
    omega

theorem PaidTwice.near (s : PaidTwice x d l) (hx : 0<x) (hd : d≤12) (hl : 13≤l) :
    ends.contains (d, word (O x (d+l-12)) (d+13) 0 0)=true := by
  obtain ⟨_,b,_,c⟩ := s.quiet hx hl
  have positive := s.gap
  have a := twelve (at_pos hx _) c
  have hv := extract checkEnds (show d-1<12 by omega)
  rw [Nat.sub_add_cancel positive,Bool.and_eq_true] at hv
  apply soundEnds (at_pos hx _)
  · rcases a with q|q
    · rw [q]; exact hv.1
    · rw [q]; exact hv.2
  · have t := (same_period hx).mp s.grows (d+1) (by omega)
    rwa [shift,show d+l-12+(d+13)=d+1+(d+l) by omega,←t]
  · intro j hj
    rw [Nat.zero_add]
    by_cases lt : j<12
    · rw [none c j lt]
      unfold due
      split <;> omega
    rw [shift,show d+l-12+j=j-12+(d+l) by omega,←periodicTax hx s.grows (j-12) (by omega)]
    rw [s.taxWithin (by omega)]
    unfold due
    split <;> split <;> omega

/-- For deficit two, up to a shift in time, the bits consist of
two odd one-payment words, or an alternating stretch and a listed suffix. -/
def pairShape (x d l : Nat) : Prop :=
  (13≤d ∧ d%2=1 ∧ l%2=1 ∧ OneTurn x d ∧ OneTurn (O x d) l) ∨
  (d≤12 ∧ (∀ i, i≤l-13 → G (O (O x (d+1)) i)=i%2) ∧
    ends.contains (d,word (O x (d+l-12)) (d+13) 0 0)=true)

/-- The reduction to two shapes does not require a window computation. -/
theorem pairOfTurns (hx : 0<x) (hp : 26≤p) (r : Repeats G x 0 p)
    (e : 2*W (O x p)+2=2*W x+p) :
    ∃ i d l, d+l=p ∧ d≤l ∧ PaidTwice (O x i) d l ∧ pairShape (O x i) d l := by
  have eq := count hx r
  obtain ⟨i,d,l,u,v,s⟩ := alignPair hx (by omega) r (by omega)
  refine ⟨i,d,l,u,v,s,?_⟩
  by_cases h : 13≤d
  · exact Or.inl ⟨h,s.far (at_pos hx i) h (by omega)⟩
  exact Or.inr ⟨by omega,(s.quiet (at_pos hx i) (by omega)).2.2.1,
    s.near (at_pos hx i) (by omega) (by omega)⟩

theorem pairBound (hx : 0<x) (hp : 26≤p) (r : Repeats G x 0 p)
    (e : 2*W (O x p)+2=2*W x+p) (u : NoBreak) :
    ∃ i d l, d+l=p ∧ d≤l ∧ d≤131 ∧ PaidTwice (O x i) d l ∧ pairShape (O x i) d l := by
  obtain ⟨i,d,l,v,w,h,q⟩ := pairOfTurns hx hp r e
  exact ⟨i,d,l,v,w,h.shorter (at_pos hx i) w u,h,q⟩

end DecimalRead.Deficit
