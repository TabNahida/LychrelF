import SignalLift
import SignalOrbit

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

/-- A single one at position j. -/
def bit (j i : Nat) : Nat := if i=j then 1 else 0

def forcing (u v : Nat → Nat) (j : Nat) := 11*diff u v j

def passes (n : Nat) (m : Int) (u v : Nat → Nat) :=
  ∃ a, Flow m (rounds n) (forcing u v) a a

def crossed (n : Nat) (m : Int) :=
  passes (2*n) m (bit 0) (bit (53*n))

def pulse (a : Int) (i : Nat) : Int := if i=0 then a else 0

theorem doubled (n : Nat) : rounds (2*n)=rounds n++rounds n := by
  have e (k : Nat) : rounds (k+n)=rounds k++rounds n := by
    induction k with
    | zero => simp [rounds]
    | succ k ih => rw [Nat.succ_add,rounds,ih,rounds,List.append_assoc]
  rw [show 2*n=n+n by omega]; exact e _

theorem halves (p : 0<n) : crossed n m ↔
    ∃ a b, Flow m (rounds n) (pulse 11) a b ∧
      Flow m (rounds n) (pulse (-11)) b a := by
  let x := forcing (bit 0) (bit (53*n))
  have i (j : Nat) (h : j<(rounds n).length) : x j=pulse 11 j := by
    rw [len] at h
    simp [x,forcing,diff,bit,pulse,show j≠53*n by omega]; split <;> simp
  have t (j : Nat) (_h : j<(rounds n).length) :
      skip (rounds n).length x j=pulse (-11) j := by
    simp [skip,len,x,forcing,diff,bit,pulse,show 53*n≠0 by omega]
    split <;> simp
  unfold crossed passes
  rw [doubled]
  constructor
  · rintro ⟨a,l⟩
    obtain ⟨b,v,w⟩ := l.split
    exact ⟨a,b,v.change i,w.change t⟩
  rintro ⟨a,b,v,w⟩
  exact ⟨a,(v.change (fun j h => (i j h).symm)).append
    (w.change (fun j h => (t j h).symm))⟩

def U (n : Nat) := F*A^n

theorem accounting (w : Bez m (K (n+1))) (a : Int) :
    ∃ k, Flow m (rounds (n+1)) (pulse a) (-(U n*k)) (U n*k) ∧
      Flow m (rounds (n+1)) (pulse (-a)) (U n*k) (-(U n*k)) := by
  obtain ⟨x,y,h⟩ := w
  have e : 10*(B^(n+1)) + 11*U n = 10*K (n+1) := by
    rw [U,←Int.mul_assoc 11,factor_F,K,Int.pow_succ A]; grind
  have one (c : Int) :
      Flow m (rounds (n+1)) (pulse c) (-(U n*(y*c))) (U n*(y*c)) := by
    change Flow m (10::(rounds (n+1)).tail) (pulse c) _ _
    refine ⟨B^(n+1)*(y*c),⟨-10*x*c,?_⟩,scale (tail_rounds n) m (y*c)⟩
    rw [show pulse c 0=c from rfl]
    grind
  exact ⟨y*a,one a,by simpa only [Int.mul_neg,Int.neg_neg] using one (-a)⟩

theorem volume (n : Nat) :
    10*H (rounds (n+1)).tail=C^(n+1)*U n := by
  change 10*H (block.tail++rounds n)=_
  rw [H_append,←Int.mul_assoc,show 10*H block.tail=C*F by decide +kernel,
    height,Int.pow_succ,U]; grind

theorem pulse_measure (a : Int) (n : Nat) :
    score (rounds (n+1)) (pulse a)=C^(n+1)*U n*a := by
  change score (10::(rounds (n+1)).tail) _=_
  have h : Silent (rounds (n+1)).tail (rest (pulse a)) := by
    intro j _; simp [rest,pulse]
  rw [score,zero_score h,Int.add_zero,←Int.mul_assoc,volume]
  rfl

/-- Multiplying all equations with the time weights and subtracting the
two half-periods detects the full new factor. -/
theorem cost (h : crossed (n+1) m) : Bez m (K (n+1)) := by
  obtain ⟨a,b,v,w⟩ := (halves (by omega)).mp h
  obtain ⟨x,r⟩ := v.transfer
  obtain ⟨y,t⟩ := w.transfer
  rw [pulse_measure] at r t
  have k : H (rounds (n+1))+D (rounds (n+1))=C^(n+1)*K (n+1) := by
    rw [height,depth,K,Int.mul_add]
  have p : 0<n+1 := by omega
  have c : Bez (C^(n+1)) (K (n+1)) := ((unit_two p).pow 21).pow _
  have f : Bez (U n) (K (n+1)) := (unit_F p).times ((unit_A p).pow n)
  apply ((c.times f).times ((unit_two p).times (unit_eleven p))).force
    (s:=y-x) (t:=C^(n+1)*(b-a))
  grind

theorem price (p : 0<n) : crossed n m ↔ Bez m (K n) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨cost,fun e => ?_⟩
    obtain ⟨_,i,j⟩ := accounting e 11
    exact (halves p).mpr ⟨_,_,i,j⟩

theorem hidden (p : 0<i) (lt : i<2*2^e) (j : Nat) :
    crossed (2^e) ((H (rounds i)-D (rounds i))^j) :=
  (price (Nat.pow_pos (by decide))).mpr (shorter p lt j)

theorem impossible (p : 0<n) :
    ¬ ∃ q, Stripe (2*n) (bit 0) (bit (53*n)) q := by
  rintro ⟨q,t⟩
  have h := (identical (by omega) t).1 0 (by omega)
  simp [bit,show 0≠53*n by omega] at h

end DecimalSignal
