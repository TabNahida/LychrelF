import PellInverse

/-! Exact inverse image after three additions. Each row uses the actual
fixed-width middle, including any leading zeros. -/
namespace PellSources
open Coded (mirrorSum value digits fromLow)
open PellFront (T target)
open PellMiddle (W Pass scale)
open PellInverse (Zero Nines Either Read)
open PellCut (Section center)
open DecimalDelay (seen)
open Guard.Budget (ten)
variable {x n : Nat} {w : W}

def Full (w : W) := mirrorSum w = scale w

theorem zero_iff (u : W) : Zero u ↔ value u = 0 := by
  change value u + value u.reverse = 0 ↔ _
  constructor
  · omega
  · intro h
    have r : value u.reverse = 0 := by
      rw [value, List.reverse_reverse]
      exact EndpointGrowth.zero_digits ten u h
    omega

theorem read0 (a h : Nat) (w : W) :
    Read a h Zero w ↔ mirrorSum w+a = h*scale w := by
  constructor
  · rintro ⟨u,_,s,z⟩
    rw [(zero_iff _).mp z,Nat.add_zero] at s
    exact s
  · intro e
    obtain ⟨v,s,z⟩ := EndpointGrowth.fixed_width ten w.length 0 (PellMiddle.size w)
    exact ⟨v,s,by rw [z,Nat.add_zero,e],(zero_iff _).mpr z⟩

theorem readEither (a : Nat) (w : W) :
    Read a 0 Either w ↔ mirrorSum w+a = 0 ∨ Pass a 0 w := by
  have eq : Read a 0 Either w ↔ Read a 0 Zero w ∨ Pass a 0 w := by
    constructor
    · rintro ⟨u,s,e,z|z⟩
      · exact .inl ⟨u,s,e,z⟩
      · exact .inr ⟨u,s,e,z⟩
    · rintro (⟨u,s,e,z⟩|⟨u,s,e,z⟩)
      · exact ⟨u,s,e,.inl z⟩
      · exact ⟨u,s,e,.inr z⟩
  rw [eq,read0,Nat.zero_mul]

def first (q : List Nat) (w : W) :=
  (q=[7,13,12] ∧ Nines w) ∨ (q=[7,13,17] ∧ Pass 1 0 w) ∨
  (q=[7,18,2] ∧ Full w) ∨ (q=[7,18,7] ∧ (Zero w ∨ Pass 0 0 w))

theorem short_iff (e : Section x 3 (n+1) w) :
    T (T (T x)) = target n ↔ first (seen x 3) w := by
  have a (r : seen x 3=[7,13,12]) : T (T (T x)) = target n ↔ Nines w := by
    rw [PellInverse.case843 e r,read0,Nat.one_mul]; rfl
  have b (r : seen x 3=[7,13,17]) : T (T (T x)) = target n ↔ Pass 1 0 w := by
    simp [PellInverse.case847 e r,readEither]
  have c (r : seen x 3=[7,18,2]) : T (T (T x)) = target n ↔ Full w := by
    rw [PellInverse.case883 e r,read0,Nat.one_mul,Nat.add_zero]; rfl
  have d (r : seen x 3=[7,18,7]) : T (T (T x)) = target n ↔ Zero w ∨ Pass 0 0 w := by
    rw [PellInverse.case887 e r,readEither,Nat.add_zero]; rfl
  constructor
  · intro t
    have len := e.1
    have pos := Middle.positive ten (show 0 < PellFront.W x by omega)
    rcases (PellFront.front pos t).2 with z|⟨_,u⟩
    · omega
    rcases u with ⟨q,_⟩|⟨q,_⟩|⟨q,_⟩|⟨q,_⟩
    · exact .inl ⟨q,(a q).mp t⟩
    · exact .inr (.inl ⟨q,(b q).mp t⟩)
    · exact .inr (.inr (.inl ⟨q,(c q).mp t⟩))
    · exact .inr (.inr (.inr ⟨q,(d q).mp t⟩))
  · rintro (⟨q,h⟩|⟨q,h⟩|⟨q,h⟩|⟨q,h⟩)
    · exact (a q).mpr h
    · exact (b q).mpr h
    · exact (c q).mpr h
    · exact (d q).mpr h

theorem long_iff (e : Section x 4 n w) :
    T (T (T x)) = target n ↔ seen x 4=[1,13,7,16] ∧ Pass 1 0 w := by
  constructor
  · intro t
    have len := e.1
    have pos := Middle.positive ten (show 0 < PellFront.W x by omega)
    rcases (PellFront.front pos t).2 with ⟨_,q,_⟩|z
    · exact ⟨q,(PellInverse.case2386 e q).mp t⟩
    · omega
  · rintro ⟨q,r⟩
    exact (PellInverse.case2386 e q).mpr r

theorem sources (p : 0 < x) :
    T (T (T x)) = target n ↔
      (PellFront.W x=n+7 ∧ first (seen x 3) (center 3 (digits ten x).reverse)) ∨
      (PellFront.W x=n+8 ∧ seen x 4=[1,13,7,16] ∧
        Pass 1 0 (center 4 (digits ten x).reverse)) := by
  have a (u : PellFront.W x = n+7) :=
    short_iff (PellCut.actual (show PellFront.W x=2*3+(n+1) by omega))
  have b (u : PellFront.W x = n+8) :=
    long_iff (PellCut.actual (show PellFront.W x=2*4+n by omega))
  constructor
  · intro h
    rcases (PellFront.front p h).2 with ⟨u,_⟩|⟨u,_⟩
    · exact .inr ⟨u,(b u).mp h⟩
    · exact .inl ⟨u,(a u).mp h⟩
  · rintro (⟨u,h⟩|⟨u,h⟩)
    · exact (a u).mpr h
    · exact (b u).mpr h

end PellSources
