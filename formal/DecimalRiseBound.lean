import DecimalRise

/-!
A cover with at most two children at a pair. At an odd-width
maximum the center parity agrees with the parity of the sum of the
profile, after correcting for the exposed high digit and two carries.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1000000

def cap (z : Option D) (m : Nat) : Nat :=
  match z with
  | none => 2^(m-2)
  | some _ => 2^(m-1)

def Match (s : Cut) (x : D) (z : Option D) (qs : List Nat) :=
  ∀ d, z=some d → (d.val+s.lo+s.hi+x.val)%2=qs.sum%2

def Covers (z : Option D) (qs : List Nat) :=
  ∀ (s : Cut) (x : D), ∃ ys : List W,
    ys.length ≤ cap z qs.length ∧
    (ys.length=cap z qs.length → Match s x z qs) ∧
    ∀ y, Profile z qs y → Tail s x y → y ∈ ys

theorem positiveCap (z : Option D) (n : Nat) : 0 < cap z n := by
  cases z <;> simp only [cap] <;> exact Nat.pow_pos (by decide)

theorem onePair (z : Option D) (q : Nat) : Covers z [q] := by
  intro s x
  have c : cap z [q].length=1 := by cases z <;> rfl
  rw [c]
  by_cases a : ∃ y, Profile z [q] y ∧ Tail s x y
  · obtain ⟨y,p,r⟩ := a
    refine ⟨[y],by simp,?_,?_⟩
    · rintro _ d rfl
      simpa using parityEnd p r
    · intro w h t
      exact List.mem_singleton.mpr (uniqueLast h t p r)
  · exact ⟨[],by simp,by simp,fun w h t => (a ⟨_,h,t⟩).elim⟩

theorem twoPairs (p q : Nat) : Covers none [p,q] := by
  intro s x
  change ∃ ys : List W, ys.length ≤ 1 ∧ (ys.length=1 → _) ∧ _
  by_cases a : ∃ y, Profile none [p,q] y ∧ Tail s x y
  · obtain ⟨y,h,r⟩ := a
    exact ⟨[y],by simp,by simp [Match],fun _ i j =>
      List.mem_singleton.mpr (uniqueTwo i j h r)⟩
  · exact ⟨[],by simp,by simp,fun _ i j => (a ⟨_,i,j⟩).elim⟩

theorem smaller {z : Option D} {qs : List Nat} (ih : Covers z qs)
    (s : Cut) (x : D) (q h : Nat) :
    ∃ ys : List W, ys.length ≤ cap z qs.length ∧
      (ys.length=cap z qs.length → h ≠ s.hi → Match s x z (q::qs)) ∧
      ∀ b t a w, Step s x q b t a → t.hi=h → Profile z qs w →
        Tail t a w → wrap x w b ∈ ys := by
  by_cases ex : ∃ b t a, Step s x q b t a ∧ t.hi=h
  · obtain ⟨b,t,a,e,rfl⟩ := ex
    obtain ⟨l,sz,good,sub⟩ := ih t a
    refine ⟨sides x b l,by simpa [sides] using sz,?_,?_⟩
    · intro len ne d u
      simp only [sides,List.length_map] at len
      have l' := good len d u
      have e' := parity e (Or.inl ne)
      rw [List.sum_cons]; omega
    · intro b' t' a' w f h p r
      obtain ⟨rfl,rfl,rfl⟩ := choice f e h
      exact List.mem_map.mpr ⟨w,sub _ p r,rfl⟩
  · have c := positiveCap z qs.length
    exact ⟨[],by simp,fun w => by simp at w;omega,fun b t a _ f h =>
      (ex ⟨b,t,a,f,h⟩).elim⟩

theorem grow {z : Option D} {qs : List Nat} (ih : Covers z qs)
    (len : 0 < span (middle z) qs)
    (dbl : cap z (qs.length+1)=2*cap z qs.length) (q : Nat) :
    Covers z (q::qs) := by
  intro s x
  obtain ⟨a,al,ag,am⟩ := smaller ih s x q 0
  obtain ⟨b,bl,bg,bm⟩ := smaller ih s x q 1
  rw [List.length_cons,dbl]
  refine ⟨a++b,by rw [List.length_append];omega,?_,?_⟩
  · intro l
    rw [List.length_append] at l
    by_cases h : s.hi = 0
    · exact bg (by omega) (by omega)
    · exact ag (by omega) (by omega)
  · intro y p r
    obtain ⟨v,t,d,w,rfl,e,i,j⟩ := peelMore p r len
    apply List.mem_append.mpr
    have := t.bits
    by_cases h : t.hi=0
    · exact Or.inl (am v t d w e h i j)
    · exact Or.inr (bm v t d w e (by omega) i j)

theorem upperCover (z : Option D) (qs : List Nat) (len : 1 ≤ qs.length) :
    Covers z qs := by
  induction qs with
  | nil => simp at len
  | cons q qs ih =>
    cases qs with
    | nil => exact onePair z q
    | cons p ps =>
      by_cases small : z=none ∧ ps=[]
      · obtain ⟨rfl,rfl⟩ := small
        exact twoPairs _ _
      apply grow (ih (by simp))
      · unfold span
        rw [List.length_cons]
        omega
      · rw [List.length_cons]
        cases z with
        | none =>
          have n : 1 ≤ ps.length := by
            by_cases o : ps.length=0
            · exact (small ⟨rfl,List.length_eq_zero_iff.mp o⟩).elim
            omega
          simp only [cap]
          rw [show ps.length+1+1-2=ps.length+1-2+1 by omega,Nat.pow_succ,Nat.mul_comm]
        | some d =>
          simp only [cap]
          rw [show ps.length+1+1-1=ps.length+1-1+1 by omega,Nat.pow_succ,Nat.mul_comm]

#print axioms upperCover
end DecimalAncestor.Rise
