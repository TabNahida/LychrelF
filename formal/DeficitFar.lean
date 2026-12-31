import DeficitPair

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

variable {l : Nat}

/-- Both paid departures are far enough apart to be 4 to 8. -/
theorem PaidTwice.eachHalf (s : PaidTwice x d l) (hx : 0<x) (hd : 13≤d) (hl : 13≤l) :
    d%2=1 ∧ OneTurn x d := by
  have b := departure hx hd s.chop.1
  have c := departure (at_pos hx d) hl s.chop.2
  have t : A x = 4 := by have := s.first; omega
  have u : A (O x d) = 4 := by have := s.second; omega
  have low (x : Nat) (v : 0<x) (a : A x=4) : G x=0 := by
    have a1 := gate v
    have a2 := hiBound x 1
    unfold up at a1
    omega
  have r := fromStep hx hd s.chop.1 s.first (t.trans u.symm)
    ((low x hx t).trans (low _ (at_pos hx d) u).symm)
  have m := r.2 (d-1) (by omega)
  rw [show d-1+1=d by omega,low _ (at_pos hx d) u] at m
  exact ⟨by omega,r⟩

theorem PaidTwice.far (s : PaidTwice x d l) (hx : 0<x) (hd : 13≤d) (hl : 13≤l) :
    d%2=1 ∧ l%2=1 ∧ OneTurn x d ∧ OneTurn (O x d) l := by
  obtain ⟨a,b⟩ := s.eachHalf hx hd hl
  obtain ⟨c,e⟩ := s.turn hx |>.eachHalf (at_pos hx d) hl hd
  exact ⟨a,c,b,e⟩

/-- The portion before the last twelve free steps alternates exactly. -/
theorem PaidTwice.quiet (s : PaidTwice x d l) (hx : 0<x) (hl : 13≤l) :
    A (O x d)=4 ∧ A (O x (d+1))=8 ∧
    (∀ i, i≤l-13 → G (O (O x (d+1)) i)=i%2) ∧
    run (O x (d+l-12)) 12=0 := by
  obtain ⟨a,b⟩ : A (O x d)=4 ∧ A (O x (d+1))=8 := by
    have v := departure (at_pos hx d) hl s.chop.2
    have w := s.second
    change A (O x d)=4 ∧ A (T (O x d))=8
    omega
  have z := s.chop.2
  rw [show l=l-1+1 by omega,run,s.second] at z
  have r : run (O x (d+1)) (l-1)=0 := by
    change run (T (O x d)) (l-1)=0
    omega
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    induction i with
    | zero => exact startBit (at_pos hx (d+1)) b
    | succ i ih =>
      have v := monotone (O x (d+1)) (show i+12≤l-1 by omega)
      rw [plus] at v
      have k := freeBlock (at_pos (at_pos hx (d+1)) i) (by omega)
      have u := ih (by omega)
      change G (T (O (O x (d+1)) i))=_
      omega
  · rw [show l-1=l-13+12 by omega,plus,shift,show d+1+(l-13)=d+l-12 by omega] at r
    omega

end DecimalRead.Deficit
