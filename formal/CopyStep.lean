import CopyColumns
import CopyPrice

/-!
From the two end copies and their remaining zero pairs, predict the
next exterior and the first three pair sums of the middle. The cost
can be read even if there are no zeros left. Only a free step will
then be used.
-/
namespace Guard.Budget
open Middle (width low high pair upper lower next)

def refCode (x : Nat) := front (pair ten x 0) (pair ten x 1)
def midCode (n i : Nat) := center (pair ten n i) (pair ten n (i+1)) (pair ten n (i+2))

def cost (n x k : Nat) := max (upper ten x 0) (upper ten n (width ten x+k))
def potential (n x k : Nat) := price (refCode x) (midCode n (width ten x+k))

theorem outside {x : Nat} (p : 0 < x) :
    external (pair ten x 0) (pair ten x 1) (upper ten x 2) = (upper ten x 0, refCode (next 10 x)) := by
  have h := highEq x 0 p
  have j := highEq x 1 p
  have a := lowEq x 0
  have b := lowEq x 1
  have z : lower ten x 0 = 0 := rfl
  simp only [z,Nat.add_zero] at a
  rw [a.1] at b
  unfold external refCode
  simp only [←j.1,←h.1,←a.2,←b.2,←h.2,←j.2]
  rcases Middle.bit ten (n:=x) (j:=0) with g|g
  · simp [g,pair]
  · have one := (Middle.grows ten x p).2 g
    simp [g,pair,one]

def forecast (n i e : Nat) :=
  internal (pair ten n i) (pair ten n (i+1)) (pair ten n (i+2)) e (upper ten n (i+3))

theorem predicted (n i e : Nat) (p : 0 < n) (small : e < 2) :
    (forecast n i e).1 = max e (upper ten n i) := by
  have b := highEq n i p
  have c := highEq n (i+1) p
  have d := highEq n (i+2) p
  unfold forecast internal
  simp only [←d.1,←c.1,←b.1]
  have h := hiBound n i
  rcases show e = 0 ∨ e = 1 by omega with z|z <;>
    rcases show upper ten n i = 0 ∨ upper ten n i = 1 by omega with w|w <;> simp [z,w]

theorem midStep {n x k : Nat} (s : Copies ten n x k) (fit : cost n x k ≤ k) :
    (forecast n (width ten x+k) (upper ten x 0)).2 =
      midCode (next 10 n) (width ten (next 10 x)+(k-cost n x k)) := by
  let i := width ten x+k
  have room := s.room
  have pos : 0 < width ten x := Middle.width_pos ten s.pos
  have nn : 0 < n := Middle.positive ten (by omega)
  have t : width ten (next 10 x) = width ten x + upper ten x 0 := (Middle.grows ten x s.pos).1
  have rise := equalRise s (by unfold cost at fit; omega)
  have l : lower ten n i = 0 := blankLow s (by omega) (by omega) (by unfold cost at fit; omega)
  have b := highEq n i nn
  have c := highEq n (i+1) nn
  have d := highEq n (i+2) nn
  have f := lowEq n i
  have g := lowEq n (i+1)
  have h := lowEq n (i+2)
  simp only [l,Nat.add_zero] at f
  rw [f.1] at g
  rw [g.1] at h
  change (forecast n i (upper ten x 0)).2 = _
  unfold forecast internal
  simp only [←d.1,←c.1,←b.1,←f.2,←g.2,←h.2,←b.2,←c.2,←d.2]
  unfold cost at fit ⊢
  change max (upper ten x 0) (upper ten n i) ≤ k at fit
  have w := hiBound n i
  rcases Middle.bit ten (n:=x) (j:=0) with e|e
  · have ne := rise.trans e
    rcases Middle.bit ten (n:=n) (j:=i) with a|a
    · have eq : width ten (next 10 x)+(k-max (upper ten x 0) (upper ten n (width ten x+k))) = i := by
        change width ten (next 10 x)+(k-max (upper ten x 0) (upper ten n i)) = i
        omega
      rw [eq]
      simp [midCode,e,a,ne,pair]
    · have eq : width ten (next 10 x)+(k-max (upper ten x 0) (upper ten n (width ten x+k))) = i-1 := by
        change width ten (next 10 x)+(k-max (upper ten x 0) (upper ten n i)) = i-1
        omega
      have last : high ten (next 10 n) (i-1) = 1 := by
        have r := fringe s (by omega)
        rw [ne,Nat.add_zero] at r
        exact r.trans a
      have zero : low ten (next 10 n) (i-1) = 0 :=
        (low_zero ten (s.blank _ (by omega) (by omega))).2.trans
          (blankLow s (by omega) (by omega) (Or.inr e))
      rw [eq]
      unfold midCode
      rw [show i-1+1 = i by omega,show i-1+2 = i+1 by omega]
      simp [e,a,ne,pair,last,zero]
  · have ne := rise.trans e
    have eq : width ten (next 10 x)+(k-max (upper ten x 0) (upper ten n (width ten x+k))) = i := by
      change width ten (next 10 x)+(k-max (upper ten x 0) (upper ten n i)) = i
      omega
    have m : high ten (next 10 n) i = upper ten n i := by
      have r := fringe s (by omega)
      rw [ne,show width ten x+k-1+1 = i by omega] at r
      exact r
    rw [eq]
    simp [e,midCode,ne,pair,m]

theorem preserved {n x k : Nat} (s : Copies ten n x k) (fit : cost n x k ≤ k) :
    Copies ten (next 10 n) (next 10 x) (k-cost n x k) := by
  have le : cost n x k ≤ 1 := by
    have a := hiBound x 0
    have b := hiBound n (width ten x+k)
    unfold cost
    omega
  by_cases z : cost n x k = 0
  · rw [z,Nat.sub_zero]
    unfold cost at z
    exact keep s (by omega) (by omega)
  have e : k = (k-cost n x k)+1 := by omega
  exact Copies.step ten (n:=n) (x:=x) (k:=k-cost n x k) (by rwa [← e])

end Guard.Budget
