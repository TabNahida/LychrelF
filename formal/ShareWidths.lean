import ShareMixed

/-! A fixed output and width determine the full family. If the
two widths both occur, the shorter one has leading pair sum eleven. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

variable {N m : Nat} {z : Option D}

theorem profile : w∈flank qs [middle z] ↔ Profile z qs w := by
  constructor
  · induction qs generalizing w with
    | nil => intro h;simp [flank] at h;rw [h];exact Profile.center
    | cons q qs ih =>
      intro h
      obtain ⟨a,b,u,p,rfl,rfl⟩ := member.mp h
      exact Profile.shell a b (ih p)
  · intro h
    induction h with
    | center => simp [flank]
    | shell x y _ ih => exact member.mpr ⟨x,y,_,ih,rfl,rfl⟩

theorem sums_ok (h : Profile z qs w) : legal qs := by
  induction h with
  | center => intro a m;contradiction
  | shell x y _ ih =>
    intro q e
    rcases List.mem_cons.mp e with h|h
    · omega
    exact ih q h

def Given (N n : Nat) (w : W) := 0<lead w ∧ w.length=n ∧ mirrorSum w=N

theorem full (p : Profile z (q::qs) w) (h : Given N n w) :
    ∀ u, u∈family q qs (middle z) ↔ Given N n u := by
  intro u
  rw [family,List.mem_filter,decide_eq_true_eq,profile]
  constructor
  · rintro ⟨g,t⟩
    exact ⟨t,(profileWidth g).trans ((profileWidth p).symm.trans h.2.1),
      (profileImage g).trans ((profileImage p).symm.trans h.2.2)⟩
  · rintro ⟨s,l,e⟩
    exact ⟨sameProfile p (l.trans h.2.1.symm) (e.trans h.2.2.symm),s⟩

theorem one_family (h : Given N n w) (l : 2≤n) :
    ∃ q qs v, 0<q ∧ legal (q::qs) ∧ ∀ u, u∈family q qs v ↔ Given N n u := by
  obtain ⟨x,y,a,rfl,g⟩ := peel (n:=n-2) (w:=w) (by rw [h.2.1];omega)
  obtain ⟨z,qs,p⟩ := hasProfile a
  have pos : 0<x.val := h.1
  have u := Profile.shell x y p
  exact ⟨_,_,_,by omega,sums_ok u,full u h⟩

theorem one_digit (h : Given N n w) (g : Given N n u) (l : n≤1) : w=u := by
  have eq : mirrorSum w=mirrorSum u := h.2.2.trans g.2.2.symm
  have nonempty : w.length≠0 := by
    intro f
    have k := h.1
    rw [List.length_eq_zero_iff.mp f] at k
    exact (Nat.lt_irrefl _ k)
  have f := h.2.1
  have z := g.2.1
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by omega)
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show u.length=1 by omega)
  simp [mirrorSum,DecimalAncestor.one] at eq
  have e : a=b := Fin.ext (by omega)
  rw [e]

theorem mixing (h : Given N (n+1) w) (g : Given N n u) :
    2≤n ∧ ∃ qs v, legal (11::qs) ∧ ∀ a, a∈family 11 qs v ↔ Given N n a := by
  have eq := h.2.2.trans g.2.2.symm
  cases n with
  | zero =>
    have p := g.1
    rw [List.length_eq_zero_iff.mp g.2.1] at p
    exact (Nat.lt_irrefl _ p).elim
  | succ n =>
    obtain ⟨a,b,v,rfl,l⟩ := peel h.2.1
    have pos : 0<a.val := h.1
    have small := mirror_bound u
    rw [g.2.1,Nat.pow_succ] at small
    rw [ImagePairs.sum,l,layer] at eq
    have one : a.val+b.val=1 := by
      by_cases big : 2≤a.val+b.val
      · have := Nat.mul_le_mul_right (10^n) big
        omega
      omega
    rw [one,Nat.one_mul] at eq
    cases n with
    | zero =>
      obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp g.2.1
      have e : mirrorSum [d]=d.val+d.val := by simp [mirrorSum,DecimalAncestor.one]
      omega
    | succ n =>
      obtain ⟨c,d,t,rfl,o⟩ := peel g.2.1
      have pos' : 0<c.val := g.1
      have hi := mirror_bound t
      rw [o] at hi
      rw [ImagePairs.sum,o,layer,Nat.pow_succ] at eq
      have eleven : c.val+d.val=11 := by
        have : c.val+d.val=1 ∨ c.val+d.val=11 := by omega
        rcases this with a|b
        · rw [a,Nat.one_mul] at eq
          omega
        exact b
      obtain ⟨z,qs,p⟩ := hasProfile t
      have a := Profile.shell c d p
      rw [eleven] at a
      exact ⟨by omega,qs,_,sums_ok a,full a g⟩

#print axioms mixing
end DecimalShare
