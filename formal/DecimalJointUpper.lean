import DecimalNoEven

/-!
A single bound allowing either input width. A parent of width n
or n-1 is enough. Intermediate words reached from both widths count
only once.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1200000

def reduce (r : Nat) := if 4 ≤ r then loss (r-1) else 0

def joint (n : Nat) :=
  if n ≤ 2 then 1
  else if n%2=0 then boundEven (n/2) + 2^(n/2-2)
  else boundOdd (n/2) + 2^(n/2-1) - reduce (n/2)

theorem jointEven (r : Nat) (h : 2 ≤ r) :
    joint (2*r)=boundEven r+2^(r-2) := by
  unfold joint
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show 2*r/2=r by omega]

theorem jointOdd (r : Nat) (h : 1 ≤ r) :
    joint (2*r+1)=boundOdd r+2^(r-1)-reduce r := by
  unfold joint
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (2*r+1)/2=r by omega]

theorem combinedOdd {qs : List Nat} {d : D} {m : Nat} (pos : 1 ≤ qs.length)
    (lim : m ≤ cap (some d) qs.length)
    (eq : m=cap (some d) qs.length → Match .c 1 (some d) qs) :
    (cover (some d) qs .a).length+m ≤ joint (2*qs.length+1) := by
  have l := bound (some d) qs
  simp only [limit] at l
  rw [jointOdd _ pos]
  simp only [cap] at lim eq
  by_cases long : 4 ≤ qs.length
  · rw [reduce,ite_eq_left long]
    by_cases u : (cover (some d) qs .a).length=boundOdd qs.length
    · by_cases v : m=2^(qs.length-1)
      · have e := eq v d rfl
        simp only [Cut.hi,Cut.lo] at e
        change (d.val+0+1+1)%2=_ at e
        obtain ⟨p,t⟩ := fullNecessary qs d long u
        have z := finishCount (qs.length-1) d (by omega)
        rw [show qs.length-1+1=qs.length by omega,← p,← size] at z
        omega
      · unfold loss;split <;> omega
    · unfold loss;split <;> omega
  · rw [reduce,ite_eq_right long];omega

def Parent (w : W) := Reached w ∨ Real .c 1 w

theorem evenPair {q : Nat} {w : W} (p : Profile none [q] w) (r : Reached w) :
    q%2=0 := by
  obtain ⟨z,pos,len,eq⟩ := r
  have l : z.length=2 := len.trans (profileWidth p)
  obtain ⟨a,b,y,rfl,m⟩ := peel (n:=0) l
  obtain rfl := List.length_eq_zero_iff.mp m
  cases p with
  | shell x y p =>
    cases p
    change mirrorSum [a,b]=value [x,y] at eq
    rw [mirrorSum,show [a,b].reverse=[b,a] by rfl,
      EndpointGrowth.two_digits,EndpointGrowth.two_digits,EndpointGrowth.two_digits] at eq
    omega

theorem oddPair {q : Nat} {w : W} (p : Profile none [q] w) (r : Real .c 1 w) :
    q%2=1 := by
  obtain ⟨b,u,rfl,e,z,m⟩ := peelOne p (tail r)
  cases z
  change Arrives .c [b] at m
  obtain ⟨v,len,h⟩ := m
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [Cut.lo,Cut.hi,mirrorSum,List.reverse_singleton,one,List.length_singleton,Nat.pow_one] at h
  change 1+b.val=q at e
  omega

theorem atMost {z : Option D} {qs : List Nat} {ys : List W}
    (nd : ys.Nodup) (ok : ∀ y ∈ ys, Profile z qs y ∧ Parent y) :
    ys.length ≤ joint (span (middle z) qs) := by
  by_cases tiny : qs=[]
  · subst qs
    have sub : ys ⊆ [middle z] := by
      intro y i
      have h := (ok y i).1
      cases h
      simp
    have r := nd.length_le_of_subset sub
    cases z <;> exact r
  have pos : 1 ≤ qs.length := by
    by_cases h : qs.length=0
    · exact (tiny (List.length_eq_zero_iff.mp h)).elim
    omega
  obtain ⟨v,l,e,u⟩ := upperCover z qs pos .c 1
  have sub : ys ⊆ cover z qs .a ++ v := by
    intro y i
    obtain ⟨p,h|h⟩ := ok y i
    · exact List.mem_append.mpr (Or.inl (complete p (arrive h)))
    · exact List.mem_append.mpr (Or.inr (u y p (tail h)))
  have len := nd.length_le_of_subset sub
  rw [List.length_append] at len
  cases z with
  | some d => exact Nat.le_trans len (combinedOdd pos l e)
  | none =>
    by_cases short : qs.length=1
    · obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp short
      by_cases h : q%2=0
      · change ys.length ≤ limit none [q].length
        apply widthPreserving (qs:=[q]) (z:=none) nd
        intro y i
        obtain ⟨p,a|a⟩ := ok y i
        · exact ⟨p,a⟩
        · have := oddPair p a; omega
      · have t : ys ⊆ v := by
          intro y i
          obtain ⟨p,a|a⟩ := ok y i
          · exact (h (evenPair p a)).elim
          · exact u y p (tail a)
        exact Nat.le_trans (nd.length_le_of_subset t) l
    · have b := bound none qs
      simp only [span,middle,List.length_nil,Nat.add_zero]
      rw [jointEven _ (by omega)]
      simp only [cap] at l
      simp only [limit] at b
      omega

#print axioms atMost
end DecimalAncestor.Rise
