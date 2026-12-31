import DeficitLimit

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- The two paid steps are at 0 and d. The other gap is l. -/
structure PaidTwice (x d l : Nat) : Prop where
  gap : 0<d
  lastGap : 0<l
  grows : Repeats G x 0 (d+l)
  sum : run x (d+l)=2
  first : tax x=1
  second : tax (O x d)=1

variable {l : Nat}

theorem PaidTwice.chop (s : PaidTwice x d l) :
    run x d=1 ∧ run (O x d) l=1 := by
  have left := monotone x s.gap
  have right := monotone (O x d) s.lastGap
  change tax x+0≤_ at left
  change tax (O x d)+0≤_ at right
  have a := s.first
  have b := s.second
  have c := s.sum
  rw [plus] at c
  omega

theorem PaidTwice.turn (s : PaidTwice x d l) (hx : 0<x) : PaidTwice (O x d) l d := by
  refine ⟨s.lastGap,s.gap,?_,?_,s.second,?_⟩
  · rw [Nat.add_comm l]
    exact after s.grows d
  · rw [Nat.add_comm l,rotate hx s.grows]
    exact s.sum
  · have c := periodicTax hx s.grows 0 (by decide)
    rw [Nat.zero_add] at c
    rw [shift,←c]
    exact s.first

theorem alignPair (hx : 0<x) (hp : 0<p) (r : Repeats G x 0 p)
    (cost : run x p=2) :
    ∃ i d l, d+l=p ∧ d≤l ∧ PaidTwice (O x i) d l := by
  have nonempty : ∃ i, i<p ∧ tax (O x i)=1 := by
    apply Classical.byContradiction
    intro h
    have a : run x p=0 := by
      apply allZero
      intro j hj
      have u := (numbers (at_pos hx j)).1
      have b : tax (O x j) ≠ 1 := fun v => h ⟨j,hj,v⟩
      omega
    omega
  obtain ⟨i,_,one⟩ := nonempty
  have a := (rotate hx r i).trans cost
  have b : run (T (O x i)) (p-1)=1 := by
    rw [show p=p-1+1 by omega,run,one] at a
    omega
  obtain ⟨j,lt,e⟩ := findStep b
  rw [along] at e
  have h : PaidTwice (O x i) (j+1) (p-(j+1)) := by
    refine ⟨by omega,by omega,?_,?_,one,e⟩
    · rw [Nat.add_sub_of_le (by omega : j+1≤p)]
      exact after r i
    · rwa [Nat.add_sub_of_le (by omega : j+1≤p)]
  by_cases t : j+1≤p-(j+1)
  · exact ⟨i,_,_,by omega,t,h⟩
  have v := h.turn (at_pos hx i)
  rw [shift] at v
  exact ⟨_,_,_,by omega,by omega,v⟩

theorem PaidTwice.shorter (s : PaidTwice x d l) (hx : 0<x) (le : d≤l) (u : NoBreak) :
    d≤131 := by
  by_cases w : d≤131
  · exact w
  have z := s.chop
  have a := s.second
  have left : run (O x (d+l-120)) 120=0 := by
    have h := z.2
    rw [show l=l-120+120 by omega,plus,shift,show d+(l-120)=d+l-120 by omega] at h
    have new := monotone (O x d) (by omega : 1≤l-120)
    change tax (O x d)+0≤_ at new
    omega
  have right : run (O x (d+l+1)) 131=0 := by
    have h := (s.turn hx).chop.2
    rw [shift,show d=d-1+1 by omega,run,show d-1+1=d by omega] at h
    have v := (s.turn hx).second
    rw [shift] at v
    have e := monotone (T (O x (d+l))) (by omega : 131≤d-1)
    change run (T (O x (d+l))) 131=0
    omega
  have mid : tax (O (O x (d+l-120)) 120)=1 := by
    rw [shift,Nat.sub_add_cancel (by omega : 120≤d+l),←shift]
    exact (s.turn hx).second
  have endCost := notAlone (at_pos hx _) mid u
  rw [shift,show d+l-120+121=d+l+1 by omega] at endCost
  omega

end DecimalRead.Deficit
