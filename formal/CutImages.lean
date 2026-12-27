import CutCount

/-!
Exact coincidences at any prescribed time. To index the distinct outputs
of all seeds of width D it suffices to forbid a finite interval of heights.
The longest finite merge delay at D >= 9 is (D-8) rounds.
-/
namespace PowerCuts.Strip
open Ordinary
set_option maxHeartbeats 1600000
variable {b r d p n i : Nat} {s u : Strip}

/-- Keep every height above n+1. Use the bottom of its parity class below it. -/
def cut (n h : Nat) := if h ≤ n+1 then h%2 else h
def freed (n h : Nat) := (h-cut n h)/2

def reduced (n : Nat) : Strip → Prop
  | tip _ => True
  | add _ h s => (h ≤ 1 ∨ n+1 < h) ∧ s.reduced n

def expandGap (n p g h : Nat) := g + freed n p + freed n h

def shrink (n p q : Nat) : Strip → Strip
  | tip g => tip (expandGap n p g q)
  | add g h s => add (expandGap n p g h) (cut n h) (s.shrink n h q)

theorem parts (n h : Nat) : cut n h + 2*freed n h = h := by
  unfold freed cut
  split <;> omega

theorem unit (n : Nat) : freed n 1 = 0 := by
  have := parts n 1
  omega

theorem cutOne (n : Nat) : cut n 1 = 1 := by
  have h := parts n 1
  rw [unit] at h
  omega

theorem trimPut (s : Strip) (n p h g q : Nat) :
    (s.put h g).shrink n p q =
      (s.shrink n p h).put (cut n h) (expandGap n h g q) := by
  induction s generalizing p <;> simp_all [put,shrink]

theorem trimFlip (s : Strip) (n p q : Nat) :
    (s.shrink n p q).flip = s.flip.shrink n q p := by
  induction s generalizing p with
  | tip g => simp [flip,shrink,expandGap]; omega
  | add g h s ih =>
    rw [shrink,flip,flip,trimPut,ih,
        show expandGap n p g h = expandGap n h g p by unfold expandGap; omega]

theorem trimEven (s : Strip) (n p q : Nat) :
    (s.shrink n p q).even = s.even := by
  induction s generalizing p <;> simp_all [shrink,even]

theorem newGap (n p g h : Nat) (a : 0 < p+h+g) :
    0 < cut n p + cut n h + expandGap n p g h := by
  have := parts n p
  have := parts n h
  unfold expandGap
  omega

theorem trimGood {q : Nat} (n : Nat) (ok : s.good p q) :
    (s.shrink n p q).good (cut n p) (cut n q) := by
  induction s generalizing p with
  | tip g => exact newGap _ _ _ _ ok
  | add g h s ih => exact ⟨newGap _ _ _ _ ok.1,ih ok.2⟩

theorem trimValid (n : Nat) (v : s.Valid) : (s.shrink n 1 1).Valid := by
  refine ⟨by rw [trimFlip,v.mirror],by rw [trimEven,v.pairs],?_⟩
  simpa only [cutOne] using trimGood n v.ok

theorem trimSpan (s : Strip) (n p : Nat) : (s.shrink n p 1).span = s.span + freed n p := by
  induction s generalizing p with
  | tip g => simp [shrink,span,expandGap,unit]
  | add g h s ih =>
    rw [shrink,span,span,ih,expandGap]
    have := parts n h
    omega

theorem trimInner (s : Strip) (n p : Nat) : (s.shrink n p 1).inner (cut n p) = s.inner p := by
  induction s generalizing p with
  | tip => rfl
  | add g h s ih =>
    rw [shrink,inner,inner,ih]
    have := parts n p
    have := parts n h
    congr 1
    unfold weight expandGap
    omega

theorem trimKey (s : Strip) (n : Nat) : (s.shrink n 1 1).key = s.key := by
  cases s with
  | tip => rfl
  | add g h s => exact trimInner _ _ _

theorem trimReduced (s : Strip) (n p : Nat) : (s.shrink n p 1).reduced n := by
  induction s generalizing p with
  | tip => trivial
  | add g h s ih =>
    exact ⟨by unfold cut; split <;> omega,ih h⟩

theorem trimLag (s : Strip) (n p : Nat) : s.lag (s.shrink n p 1) ≤ n := by
  induction s generalizing p with
  | tip => exact Nat.zero_le _
  | add g h s ih =>
    rw [shrink,lag]
    have x := ih h
    unfold waitFor cut
    grind -verbose

theorem reducedLag (a : s.reduced n) (c : u.reduced n) (k : s.lag u ≤ n) : s.lag u = 0 := by
  induction s generalizing u with
  | tip => cases u <;> rfl
  | add g h s ih =>
    cases u with
    | tip => rfl
    | add f j u =>
      rw [lag] at k ⊢
      rw [ih a.2 c.2 (by omega)]
      have := a.1
      have := c.1
      unfold waitFor at k ⊢
      by_cases e : h=j <;> simp only [e,↓reduceIte] at k ⊢ <;> omega

theorem sameWidth (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (w : u.Valid)
    (size : s.span = u.span) (i : Nat) :
    orbit b (s.seed b) i = orbit b (u.seed b) i ↔
      s.key=u.key ∧ s.lag u ≤ i/(r+2) := by
  have x := exactTime hb power v w (i:=0) (j:=0) size i
  simpa [run,Nat.le_div_iff_mul_le (by omega : 0 < r+2)] using x

theorem imageIndex (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (i : Nat) :
    ∃ u : Strip, u.Valid ∧ u.span=s.span ∧ u.reduced (i/(r+2)) ∧
      orbit b (s.seed b) i = orbit b (u.seed b) i ∧
      ∀ z : Strip, z.Valid → z.span=s.span → z.reduced (i/(r+2)) →
        orbit b (s.seed b) i = orbit b (z.seed b) i → z=u := by
  let n := i/(r+2)
  let u := s.shrink n 1 1
  have w := trimValid n v
  have size : u.span=s.span := by rw [show u=s.shrink n 1 1 by rfl,trimSpan,unit,Nat.add_zero]
  have red := trimReduced s n 1
  have e := (sameWidth hb power v w size.symm i).mpr ⟨(trimKey _ _).symm,trimLag _ _ _⟩
  refine ⟨u,w,size,red,e,?_⟩
  intro z a f c eq
  have d := f.trans size.symm
  have h := (sameWidth hb power a w d i).mp (eq.symm.trans e)
  exact (equalIff a w d h.1).mpr (reducedLag c red h.2)

theorem maxLag (s u : Strip) : s.lag u ≤ max s.span u.span - 4 := by
  induction s generalizing u with
  | tip => cases u <;> exact Nat.zero_le _
  | add g h s ih =>
    cases u with
    | tip => exact Nat.zero_le _
    | add a j u =>
      rw [lag,span,span]
      have := ih u
      unfold waitFor
      split <;> omega

theorem deadline (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (w : u.Valid)
    (size : s.span = u.span) (classEq : s.key=u.key) :
    orbit b (s.seed b) ((s.span-4)*(r+2)) = orbit b (u.seed b) ((s.span-4)*(r+2)) := by
  rw [sameWidth hb power v w size,Nat.le_div_iff_mul_le (by omega)]
  have cap := maxLag s u
  exact ⟨classEq,Nat.mul_le_mul_right _ (by omega)⟩

theorem sharp (hb : 1 < b) (power : 2^(r+1)=b) (k : Nat) :
    ∃ x y, width b x=k+9 ∧ width b y=k+9 ∧ Coded.Lychrel hb x ∧ Coded.Lychrel hb y ∧
      (∀ t, orbit b x t = orbit b y t ↔ (k+1)*(r+2) ≤ t) := by
  let a := add 0 (k+2) (tip 0)
  let z := add 1 k (tip 1)
  have v : a.Valid := ⟨rfl,rfl,by simp [a,good]; omega⟩
  have w : z.Valid := ⟨rfl,rfl,by simp [z,good]⟩
  have x : a.span+4=k+9 := by simp [a,span]
  have y : z.span+4=k+9 := by simp [z,span]; omega
  have eq : a.lag z=k+1 := by simp [a,z,lag,waitFor]
  refine ⟨_,_,(seedData hb a).2.1.trans x,(seedData hb z).2.1.trans y,
    strict hb power v,strict hb power w,?_⟩
  intro t
  rw [sameWidth hb power v w (by omega),Nat.le_div_iff_mul_le (by omega),eq]
  exact and_iff_right rfl

#print axioms imageIndex
#print axioms deadline
#print axioms sharp
end PowerCuts.Strip
