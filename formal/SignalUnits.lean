import SignalBlock

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

/-- Bézout identities keep the arithmetic independent of a factorization. -/
def Bez (a b : Int) := ∃ x y : Int, a*x+b*y=1

theorem Bez.sym (p : Bez a b) : Bez b a := by
  obtain ⟨u,v,h⟩ := p
  exact ⟨v,u,by omega⟩

theorem Bez.of_dvd (p : Bez a b) (h : c ∣ a) : Bez c b := by
  obtain ⟨u,v,t⟩ := p
  obtain ⟨g,h⟩ := h
  exact ⟨g*u,v,by rw [←Int.mul_assoc,←h]; exact t⟩

theorem Bez.times (p : Bez a c) (q : Bez b c) : Bez (a*b) c := by
  obtain ⟨u,v,o⟩ := p
  obtain ⟨x,y,l⟩ := q
  exact ⟨u*x,v+a*u*y,by grind⟩

theorem Bez.pow (p : Bez a b) (n : Nat) : Bez (a^n) b := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n h => rw [Int.pow_succ]; exact h.times p

theorem Bez.move (p : Bez a b) (q : b ∣ c-a) : Bez c b := by
  obtain ⟨u,v,t⟩ := p
  obtain ⟨g,h⟩ := q
  exact ⟨u,v-g*u,by grind⟩

def K (n : Nat) := A^n+B^n

theorem base : Bez A B := by
  have l : Bez 2 5 := ⟨3,-1,by decide⟩
  have r : Bez 11 5 := ⟨1,-2,by decide⟩
  exact ((((l.pow 11).times (r.pow 21)).sym).pow 21).sym

theorem left_unit (n : Nat) : Bez (A^n) (K n) :=
  (((base.pow n).sym.pow n).move (c:=K n) ⟨1,by rw [K]; omega⟩).sym

theorem right_unit (n : Nat) : Bez (B^n) (K n) :=
  (((base.sym.pow n).sym.pow n).move (c:=K n) ⟨1,by rw [K]; omega⟩).sym

theorem unit_A (p : 0<n) : Bez A (K n) := by
  cases n with
  | zero => omega
  | succ n => exact (left_unit (n+1)).of_dvd (by rw [Int.pow_succ];simp)

theorem unit_B (p : 0<n) : Bez B (K n) := by
  cases n with
  | zero => omega
  | succ n => exact (right_unit (n+1)).of_dvd (by rw [Int.pow_succ];simp)

theorem unit_two (p : 0<n) : Bez 2 (K n) :=
  (unit_A p).of_dvd (by decide)

theorem unit_eleven (p : 0<n) : Bez 11 (K n) :=
  (unit_A p).of_dvd (by decide)

theorem Bez.force (p : Bez c b) (q : c=a*s+b*t) : Bez a b := by
  obtain ⟨u,v,h⟩ := p
  exact ⟨s*u,v+t*u,by grind⟩

theorem pow_diff (x y : Int) (k : Nat) : x-y ∣ x^k-y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨x*r+y^k,?_⟩
    rw [Int.pow_succ,Int.pow_succ]; grind

theorem pow_sum (x y : Int) (p : j%2=1) : x+y ∣ x^j+y^j := by
  have l (k : Nat) : x+y ∣ x^(2*k+1)+y^(2*k+1) := by
    induction k with
    | zero => simp [Int.pow_one]
    | succ k ih =>
      obtain ⟨r,h⟩ := ih
      refine ⟨x*x*r+(y-x)*y^(2*k+1),?_⟩
      rw [show 2*(k+1)+1=2*k+1+2 by omega,Int.pow_add,Int.pow_add]
      grind
  rw [show j=2*(j/2)+1 by omega]; exact l _

theorem odd_multiple (p : 0<i) (lt : i<2*2^e) :
    ∃ j, j%2=1 ∧ i ∣ 2^e*j := by
  induction e generalizing i with
  | zero => exact ⟨1,rfl,by rw [show i=1 by omega]; simp⟩
  | succ e ih =>
    by_cases h : i%2=1
    · exact ⟨i,h,Nat.dvd_mul_left _ _⟩
    rw [Nat.pow_succ] at lt
    obtain ⟨j,o,t,k⟩ := ih (i:=i/2) (by omega) (by omega)
    refine ⟨j,o,t,?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, k]
    conv => rhs; lhs; rw [show i=2*(i/2) by omega]
    rw [Nat.mul_comm 2, Nat.mul_right_comm]

/-- The sign change after half a dyadic period isolates factors absent at
*every* shorter number of copies of the underlying block. -/
theorem new_part (p : 0<i) (lt : i<2*2^e) : Bez (N i) (K (2^e)) := by
  have h : 0<2^e := Nat.pow_pos (by decide)
  obtain ⟨j,o,t,k⟩ := odd_multiple p lt
  have a : N i ∣ A^(2^e*j)-B^(2^e*j) := by
    rw [k,Int.pow_mul,Int.pow_mul]; exact pow_diff _ _ _
  have b : K (2^e) ∣ A^(2^e*j)+B^(2^e*j) := by
    rw [Int.pow_mul,Int.pow_mul]; exact pow_sum _ _ o
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  apply ((unit_two h).times ((unit_B h).pow (2^e*j))).force (s:=-x) (t:=y)
  rw [Int.mul_neg,←u,←v]; omega

theorem shorter (p : 0<i) (lt : i<2*2^e) (j : Nat) :
    Bez ((H (rounds i)-D (rounds i))^j) (K (2^e)) := by
  rw [det]
  have h : 0<2^e := Nat.pow_pos (by decide)
  exact ((((unit_two h).pow 21).pow i).times (new_part p lt)).pow j

end DecimalSignal
