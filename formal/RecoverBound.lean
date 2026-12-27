import RecoverUnique

/-! The integer recurrence gives a uniform upper bound even when the
radix is not specified. Bound the two terminal forms by propagating
their coefficients backwards with a conserved quadratic form. -/
namespace RecoverBase
open Shift Middle
set_option maxHeartbeats 3400000
variable {b x i j d r m t : Nat} {hb : 1<b} {A B : Int} {Q : Nat → Nat}

def norm (m : Nat) (A B : Int) :=
  (m:Int)*m*A*A+A*B+B*B

def bounded (m t : Nat) (A B : Int) :=
  norm m A B ≤ (4*(m:Int)*m-1)*t*t

theorem square (a : Int) : 0≤a*a := by
  rw [←Int.natAbs_mul_self]
  omega

theorem control (pos : 1≤m) (h : bounded m t A B) : A.natAbs ≤ 2*t := by
  have k : 0<4*(m:Int)*m-1 := by
    have q := Nat.mul_self_le_mul_self pos
    have w : 1≤(m:Int)*m := by rw [←Int.natCast_mul];omega
    rw [Int.mul_assoc]
    omega
  have z : (4*(m:Int)*m-1)*(A*A)+(A+2*B)*(A+2*B)=4*norm m A B := by
    unfold norm;grind -verbose
  have g := square (A+2*B)
  have w : (4*(m:Int)*m-1)*(A*A) ≤ (4*(m:Int)*m-1)*(↑(2*t:Nat)*↑(2*t:Nat)) := by
    rw [show (4*(m:Int)*m-1)*(↑(2*t:Nat)*↑(2*t:Nat))=
      4*((4*(m:Int)*m-1)*t*t) by simp only [Int.natCast_mul];grind -verbose]
    unfold bounded at h
    omega
  have q := Int.le_of_mul_le_mul_left w k
  rw [←Int.natAbs_mul_self,←Int.natCast_mul,Int.ofNat_le] at q
  by_cases a : A.natAbs≤2*t
  · exact a
  have s := Nat.mul_self_le_mul_self (show 2*t+1≤A.natAbs by omega)
  rw [Nat.mul_succ,Nat.succ_mul] at s
  omega

theorem back (h : bounded m t A B) :
    bounded m (m*t) (A+B) (-((m:Int)*m*A)) := by
  have eq : norm m (A+B) (-((m:Int)*m*A))=(m:Int)*m*norm m A B := by
    unfold norm;grind -verbose
  unfold bounded at *
  rw [eq,Int.natCast_mul]
  have a := Int.mul_le_mul_of_nonneg_left h (square (m:Int))
  exact Int.le_trans a (Int.le_of_eq (by grind -verbose))

theorem backward (pos : 1≤m) (h : bounded m t A B)
    (small : ∀ i, i≤j → Q i<4*m) :
    (A*solve m 0 Q (j+1)+B*solve m 0 Q j).natAbs ≤ 8*(j+1)*t*m^(j+1) := by
  induction j generalizing A B t with
  | zero =>
    simp only [solve,Int.zero_add,Int.mul_zero,Int.add_zero,Int.natAbs_mul,
      Int.natAbs_natCast]
    have a := Nat.mul_le_mul (control pos h) (Nat.le_of_lt (small 0 (by omega)))
    exact Nat.le_trans a (Nat.le_of_eq (by grind -verbose))
  | succ j ih =>
    have eq : A*solve m 0 Q (j+2)+B*solve m 0 Q (j+1)=
        ((A+B)*solve m 0 Q (j+1)+(-((m:Int)*m*A))*solve m 0 Q j) +
        A*(m:Int)^(j+1)*Q (j+1) := by rw [solve];grind -verbose
    rw [eq]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    have f := ih (back h) (fun i e => small i (by omega))
    have g : (A*(m:Int)^(j+1)*Q (j+1)).natAbs≤2*t*m^(j+1)*(4*m) := by
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (control pos h))
        (Nat.le_of_lt (small _ (by omega)))
    apply Nat.le_trans (Nat.add_le_add f g)
    apply Nat.le_of_eq
    rw [Nat.pow_succ m (j+1)]
    grind -verbose

theorem boundEven (pos : 1≤m) (small : ∀ i, i≤j → Q i<4*m) :
    (solve m 0 Q (j+1)-(m:Int)*solve m 0 Q j).natAbs ≤ 8*(j+1)*m^(j+1) := by
  have h : bounded m 1 1 (-(m:Int)) := by
    have f : 1≤(m:Int)*m := by
      have t := Nat.mul_self_le_mul_self pos
      rw [←Int.natCast_mul];omega
    unfold bounded norm
    simp only [Int.natCast_one,Int.mul_one,Int.one_mul,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    grind -verbose
  have q := backward pos h small
  simpa [Int.sub_eq_add_neg,Int.neg_mul] using q

theorem boundOdd (pos : 1≤m) (small : ∀ i, i≤j+1 → Q i<4*m) :
    (solve m 0 Q (j+2)-(m:Int)^2*solve m 0 Q j).natAbs ≤ 4*(2*j+3)*m^(j+2) := by
  have h : bounded m m 1 (-2*(m:Int)*m) := by
    unfold bounded norm; grind -verbose
  have eq : solve m 0 Q (j+2)-(m:Int)^2*solve m 0 Q j=
      (1*solve m 0 Q (j+1)+(-2*(m:Int)*m)*solve m 0 Q j)+(m:Int)^(j+1)*Q (j+1) := by
    rw [solve];grind -verbose
  rw [eq]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  have u := backward pos h (j:=j) (Q:=Q) (fun i e => small _ (by omega : i≤_))
  have c := Nat.mul_le_mul_left (m^(j+1)) (Nat.le_of_lt (small _ (Nat.le_refl _)))
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
  apply Nat.le_trans (Nat.add_le_add u c)
  apply Nat.le_of_eq
  rw [Nat.pow_succ m (j+1)]
  grind -verbose

theorem coefficients (s : Schedule hb x r) (len : i<width hb x) :
    (record hb x r).Q (2^r) i<4*2^r := by
  have g := (history s len (Nat.le_refl r)).bounds
  have a : up hb x i r≤1 := bit_bound hb _ _
  have l : down hb x (i+1) r≤1 := bit_bound hb _ _
  have z := Nat.mul_le_mul_left (2^r) (show up hb x i r+down hb x (i+1) r≤2 by omega)
  simp only [Record.Q,record]
  omega

theorem closeBound (pos : 1≤m) (size : 1<d) (small : ∀ i, i<d → Q i<4*m) :
    (close m d 0 Q).natAbs≤4*d*m^((d+1)/2) := by
  let n := (d+1)/2
  by_cases even : d%2=0
  · let j := n-1
    have a : n=j+1 := by unfold j n; omega
    change (solve m 0 Q n-(m:Int)^(n-(d-1-n))*solve m 0 Q (d-1-n)).natAbs≤4*d*m^n
    rw [show d-1-n=j by unfold j n;omega,a,show j+1-j=1 by omega,Int.pow_one,
      show 4*d=8*(j+1) by unfold j n;omega]
    exact boundEven pos (fun i e => small _ (by unfold j n at e;omega))
  · let j := n-2
    have a : n=j+2 := by unfold j n;omega
    change (solve m 0 Q n-(m:Int)^(n-(d-1-n))*solve m 0 Q (d-1-n)).natAbs≤4*d*m^n
    rw [show d-1-n=j by unfold j n;omega,a,show j+2-j=2 by omega,
      show 4*d=4*(2*j+3) by unfold j n;omega]
    exact boundOdd pos (fun i e => small _ (by unfold j n at e;omega))

theorem height (s : Schedule hb x r) (delay : 0<r) :
    b≤4*width hb x*(2^r)^((width hb x+1)/2) := by
  by_cases size : 1<width hb x
  · have bound := closeBound (Nat.two_pow_pos r) size (fun _ h => coefficients s h)
    have eq := fraction s size
    have e := Int.natAbs_pos.mpr (nonzero s size delay)
    have h := Nat.mul_le_mul_left b e
    unfold numerator at eq
    dsimp only at eq
    rw [eq,Int.natAbs_mul,Int.natAbs_natCast] at bound
    exact Nat.le_trans (by simpa using h) bound
  have w : width hb x=1 := by have := nonempty hb s.pos;omega
  have f := firstLast hb s.pos
  rw [w,lowMore hb s.pos 0,s.first] at f
  obtain ⟨e,g,_⟩ := firstPair s
  rw [f] at e
  rw [w]
  change b≤4*1*(2^r)^1
  rw [Nat.pow_one]
  omega

#print axioms height
end RecoverBase
