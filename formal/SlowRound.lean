import SlowClock

/-! The full delay and two final zeros force every exterior pair.
The last high digit in the second position is not assumed here. -/
namespace Slow
open Middle Shift PowerRoots
set_option maxHeartbeats 2300000
variable {b x r t k n : Nat} {hb : 1<b}

def At (hb : 1<b) (x d : Nat) : Prop :=
  high hb x 0=d+(1-d) ∧ low hb x 0=d ∧
  high hb x 1=d ∧ low hb x 1=d-1

structure Round (hb : 1<b) (x r : Nat) : Prop where
  held : Held hb x r
  zero : low hb (atTime b x (r+1)) 0=0
  second : low hb (atTime b x (r+1)) 1=0

theorem Round.codes (z : Round hb x r) (pow : 2^r=b) (w : 1<width hb x) :
    At hb x 0 ∧ code (up hb x 1) r=0 ∧ code (up hb x 2) r+1=b := by
  have p := positive hb (n:=x) (by omega)
  obtain ⟨i,j,a⟩ := z.held.outer pow p z.zero
  obtain ⟨f,e⟩ := z.held.first p
  rw [pow,a,i,j] at e
  simp only [Nat.add_zero,Nat.mul_one] at e
  have h := z.held.pre p w
  have m := h.total
  rw [pow,a,(h.stuck a).1 f,f] at m
  simp only [Nat.add_zero,Nat.mul_zero] at m
  have w' : 1<width hb (atTime b x r) := by rw [show width hb (atTime b x r)=_ from z.held];exact w
  have c := col hb (n:=atTime b x r) w'
  have d := col hb (n:=atTime b x r) (nonempty hb (pos p r))
  have y : lower hb (atTime b x r) 0=0 := rfl
  have s : low hb (next b (atTime b x r)) 1=0 := z.second
  have carry : lower hb (atTime b x r) 1=1 := by
    unfold Col at d; rw [e,y,Nat.zero_add] at d; omega
  have u : pair hb (atTime b x r) 1=b-1 := by unfold Col at c;rw [carry] at c;omega
  have h0 : high hb x 1+low hb x 1=0 := by
    apply Classical.byContradiction;intro q
    have := Nat.le_mul_of_pos_right b (show 0<high hb x 1+low hb x 1 by omega)
    omega
  rw [h0,Nat.mul_zero,u,show 1+1=2 from rfl] at m
  exact ⟨⟨i,j,by omega,by omega⟩,a,by omega⟩

theorem every {bit : Nat → Nat} (lim : ∀ i, bit i≤1) :
    code bit r<2^r ∧ (code bit r=0 → ∀ i, i<r → bit i=0) ∧
      (code bit r+1=2^r → ∀ i, i<r → bit i=1) := by
  induction r with
  | zero => simp [code]
  | succ r ih =>
    rw [code,Nat.pow_succ]
    have h := lim r
    refine ⟨by omega,?_,?_⟩
    · intro e i z
      by_cases eq : i=r
      · rw [eq];omega
      exact ih.2.1 (by omega) _ (by omega)
    · intro e i z
      by_cases eq : i=r
      · rw [eq];omega
      exact ih.2.2 (by omega) _ (by omega)

def index : Nat → Nat
  | 0 => 0
  | i+1 => 2^i

theorem clock (i : Nat) :
    (index i+(1-index i))+index i = 2^i ∧
    index i+(index i-1)+1 = 2^i := by
  cases i with
  | zero => decide
  | succ i =>
    have p : 0 < 2^i := Nat.pow_pos (by decide)
    simp only [index,Nat.pow_succ]
    omega

theorem Round.atStep (z : Round hb x r) (pow : 2^r=b) (w : 1<width hb x)
    (l : t≤r) : At hb (atTime b x t) (index t) := by
  obtain ⟨initial,first,second⟩ := z.codes pow w
  have p := positive hb (n:=x) (by omega)
  induction t with
  | zero => exact initial
  | succ t ih =>
    have lt : t<r := l
    have d := ih (by omega)
    have lim (j i) : up hb x j i≤1 := bit_bound hb _ _
    have a : upper hb (atTime b x t) 1=0 := (every (lim 1)).2.1 first t lt
    have f : upper hb (atTime b x t) 2=1 := (every (r:=r) (lim 2)).2.2
      (second.trans pow.symm) t lt
    have q := col hb (n:=atTime b x t) (nonempty hb (pos p t))
    have v := col hb (n:=atTime b x t) (Nat.lt_of_lt_of_le w (mono hb x (Nat.zero_le t)))
    have no := z.held.plain p lt
    have y : lower hb (atTime b x t) 0=0 := rfl
    have m : 2^t<b := Nat.lt_of_lt_of_eq
      ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr lt) pow
    have pc : 0<2^t := Nat.pow_pos (by decide)
    have u := clock t
    have q0 : pair hb (atTime b x t) 0 = 2^t := by
      unfold pair;rw [d.1,d.2.1];omega
    have q1 : pair hb (atTime b x t) 1 +1=2^t := by
      unfold pair;rw [d.2.2.1,d.2.2.2];omega
    unfold Col at q v
    rw [q0,Nat.zero_add,a,y] at q
    rw [show 1+1=2 from rfl,f,a] at v
    rw [no] at q v
    unfold At at d ⊢
    simp only [index,Nat.add_zero] at q v ⊢
    change high hb (next b (atTime b x t)) 0=_ ∧ low hb (next b (atTime b x t)) 0=_ ∧
      high hb (next b (atTime b x t)) 1=_ ∧ low hb (next b (atTime b x t)) 1=_
    omega

theorem Round.widths (z : Round hb x r) (w : 1<width hb x) :
    width hb (atTime b x (r+1))=width hb x+1 := by
  have p := positive hb (n:=x) (by omega)
  have q := (grows hb _ (pos (b:=b) p r)).1
  rw [show width hb (atTime b x r)=_ from z.held,finalCarry hb (pos p r) z.zero] at q
  exact q

#print axioms Round.atStep
end Slow
