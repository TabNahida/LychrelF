import UniformRatio

/-! For a shared record the periods can be read in either column
alone. They are exactly the periods of the normalized offsets modulo one. -/
namespace Cadence.Uniform
set_option maxHeartbeats 4100000
variable {g d j l t s : Nat} {H : Rhythm g} {u v : Sheet H} {b B : Int}

def KPeriod (u : Sheet H) (l t : Nat) := ∀ j, j<l → Cyclic t (u.record.K j)
def LPeriod (u : Sheet H) (l t : Nat) := ∀ j, j<l → Cyclic t (u.record.L j)

namespace Actual
variable (p : Actual u B d) (r : Actual u b d) (lt : b<B) (same : Fixed H s)

theorem sums (dep : l≤d) (period : LPeriod u l t) (same : Fixed H s) :
    Cyclic t (p.diff r l) := by
  induction l with
  | zero => intro i; simp [diff,(p.root _).1,(r.root _).1]
  | succ l ih =>
    have prior := ih (by omega) (fun j k => period j (by omega))
    have z := p.wraps r (l+1)
    have f (i : Nat) :
        p.diff r (l+1) (i+1+t)-p.diff r (l+1) (i+1) =
          ((2^s:Nat):Int)*(p.diff r (l+1) (i+t)-p.diff r (l+1) i) := by
      rw [Nat.add_right_comm,p.transport r dep,p.transport r dep,prior i,period l (by omega) i,
        same.equal,same.equal]
      grind
    have step (i : Nat) (h : p.diff r (l+1) i < p.diff r (l+1) (i+t)) :
        p.diff r (l+1) (i+1) < p.diff r (l+1) (i+1+t) := by
      have e := Int.mul_pos (show 0<((2^s:Nat):Int) by have := same.large; omega)
        (show 0<p.diff r (l+1) (i+t)-p.diff r (l+1) i by omega)
      rw [←f] at e
      omega
    intro i
    apply Int.le_antisymm (regain z H.pos step i)
    have y : Cyclic g (fun i => -p.diff r (l+1) i) := by intro k; dsimp; rw [z k]
    apply Int.le_of_neg_le_neg
    apply regain y H.pos _ i
    intro k h
    have e := Int.mul_neg_of_pos_of_neg (show 0<((2^s:Nat):Int) by have := same.large; omega)
      (show p.diff r (l+1) (k+t)-p.diff r (l+1) k<0 by omega)
    rw [←f] at e
    omega

theorem fromL (lt : b<B) (same : Fixed H s) (dep : l≤d) (period : LPeriod u l t) :
    (p.flow r lt same).Turn l t :=
  fun _ i le => Cong.of_eq (p.sums r (Nat.le_trans le dep)
    (fun j h => period j (Nat.lt_of_lt_of_le h le)) same i)

theorem fromTurn (lt : b<B) (same : Fixed H s) (dep : l≤d)
    (turn : (p.flow r lt same).Turn l t) : KPeriod u l t := by
  let w := p.rails r lt same
  intro j h i
  have past := w.repeats (Nat.le_trans (Nat.le_of_lt h) dep)
    (fun k r a => turn k r (by omega))
  have next := w.repeats (Nat.le_trans h dep)
    (fun k r a => turn k r (by omega))
  have f : Cyclic t (u.f j) := w.bits (Nat.le_trans h dep)
    (fun k r a => turn k r (by omega))
  have e : Cyclic t (u.e j) := past.e
  have c : Cyclic t (low u j) := past.c
  have y : Cyclic t (high u (j+1)) := next.r
  rw [sumK,sumK,same.equal,same.equal,f i,e i,c i,y i]

include p r lt same in
theorem fromK (dep : l≤d) (period : KPeriod u l t) : LPeriod u l t := by
  let w := p.rails r lt same
  let F := p.flow r lt same
  have rootBits (j : Nat) (h : j≤l) :
      Cyclic t (u.e j) ∧ Cyclic t (low u j) ∧ Cyclic t (high u j) := by
    induction j with
    | zero =>
      exact ⟨fun i => by rw [(p.root _).2.1,(p.root _).2.1],
        fun i => by rw [(root p.toColumns _).1,(root p.toColumns _).1],
        fun i => by rw [(root p.toColumns _).2,(root p.toColumns _).2]⟩
    | succ j ih =>
      obtain ⟨e,c,y⟩ := ih (by omega)
      have jd : j<d := by omega
      have both (i : Nat) : u.f j (i+t)=u.f j i ∧ high u (j+1) (i+t)=high u (j+1) i := by
        have k := period j h i
        rw [sumK,sumK,same.equal,same.equal,e i,c i] at k
        have v := highRange p.toColumns jd (i+t)
        have z := highRange p.toColumns jd i
        rw [same.equal] at v z
        have a := quotient (show ((2^s:Nat):Int)*(u.e j i+u.f j (i+t))+high u (j+1) (i+t)=
          ((2^s:Nat):Int)*(u.e j i+u.f j i)+high u (j+1) i by omega) v z
        exact ⟨by omega,a.2⟩
      have align (i : Nat) : u.e (j+1) i=u.f j i ∧ low u (j+1) i=high u j i :=
        w.aligned jd ((F.good w.borders jd).2 (by omega)) i
      exact ⟨fun i => by rw [(align _).1,(align i).1,(both i).1],
        fun i => by rw [(align _).2,(align i).2,y i],fun i => (both i).2⟩
  intro j h i
  have jd : j<d := by omega
  have align (i : Nat) : u.e (j+1) i=u.f j i ∧ low u (j+1) i=high u j i :=
    w.aligned jd ((F.good w.borders jd).2 (by omega)) i
  have e := (rootBits (j+1) h).1
  have f : Cyclic t (u.f j) := fun i => by rw [←(align _).1,←(align i).1,e i]
  rw [p.L same,p.L same,Nat.add_right_comm i t 1,e i,f i,f (i+1),
    (rootBits (j+1) h).2.1 i,(rootBits j (by omega)).2.2 i]

variable (q : Actual v b d)
include p q in
theorem periods (lt : b<B) (same : Fixed H s) (eq : Same u v d) (dep : l≤d) :
    KPeriod u l t ↔ LPeriod u l t :=
  ⟨p.fromK (p.share q eq) lt same dep,fun e =>
    p.fromTurn (p.share q eq) lt same dep (p.fromL (p.share q eq) lt same dep e)⟩

include p q in
theorem stable (lt : b<B) (same : Fixed H s) (eq : Same u v d)
    (short : (B-b).toNat < (2^s-1)^(d-1)*(2^s+1)) :
    KPeriod u d 1 ∧ LPeriod u d 1 ∧ (2^s-1)^d ∣ (B-b).toNat := by
  let r := p.share q eq
  let F := p.flow r lt same
  have bd := (p.rails r lt same).borders
  have turn : F.Turn d 1 := by
    have pd := p.pos
    have e : d-1+1=d := by omega
    have u : F.Turn (d-1+1) 1 := by
      apply Classical.byContradiction
      intro no
      have := F.threshold bd (by omega : d-1<d) no
      omega
    rwa [e] at u
  have y := p.fromTurn r lt same (Nat.le_refl _) turn
  obtain ⟨n,den⟩ := denominator F.pos (F.x d)
  rw [←F.exact bd (Nat.le_refl _) den turn]
  exact ⟨y,(p.periods q lt same eq (Nat.le_refl _)).mp y,F.divisible den⟩

end Actual
end Cadence.Uniform
