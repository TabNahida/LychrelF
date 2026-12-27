import RecoverColumns

/-! A base can be recovered by two integer recurrences involving
only the carry record. No trigonometry or parity-specific weights. -/
namespace RecoverBase
open Shift Middle
set_option maxHeartbeats 3200000
variable {b r x i m n : Nat} {hb : 1<b}

def solve (m : Nat) (init : Int) (w : Nat → Nat) : Nat → Int
  | 0 => init
  | 1 => init+w 0
  | j+2 => solve m init w (j+1) - (m:Int)^2*solve m init w j +
      (m:Int)^(j+1)*w (j+1)

theorem preserve (w : Nat → Nat) (first : ∃ v, w 0=m*v) (i : Nat) :
    ∃ k : Int, solve m 1 w i=1+(m:Int)*k := by
  induction i with
  | zero => exact ⟨0,by simp [solve]⟩
  | succ i ih =>
    obtain ⟨k,g⟩ := ih
    cases i with
    | zero =>
      obtain ⟨v,h⟩ := first
      exact ⟨v,by simp [solve,h]⟩
    | succ i =>
      refine ⟨k-m*solve m 1 w i+(m:Int)^i*w (i+1),?_⟩
      rw [solve,g,Int.pow_succ]
      grind -verbose

theorem term {Y P Q : Nat → Nat}
    (z : Y 0=b)
    (f : ∀ j, j+1<n → m*(prev Y j+Y (j+1))+Q j=Y j+b*P j)
    (ok : i<n) :
    (m:Int)^i*Y i=b*solve m 1 P i-solve m 0 Q i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [solve,z]
    | succ i =>
      have step : (m:Int)*(prev Y i+(Y (i+1):Int))+Q i=Y i+(b:Int)*P i := by
        simpa only [Int.natCast_add,Int.natCast_mul] using congrArg (fun u : Nat => (u:Int)) (f i ok)
      cases i with
      | zero =>
        simp only [prev,z,Int.natCast_zero] at step
        rw [solve,solve,Int.pow_one]
        grind -verbose
      | succ i =>
        have e := ih i (by omega) (by omega)
        have d := ih (i+1) (by omega) (by omega)
        rw [prev] at step
        have r := congrArg ((m:Int)^(i+1)*·) step
        rw [solve,solve]
        simp only [Int.pow_succ] at e d r ⊢
        grind -verbose

def close (m d : Nat) (init : Int) (w : Nat → Nat) : Int :=
  let t := (d+1)/2
  let j := d-1-t
  solve m init w t - (m:Int)^(t-j)*solve m init w j

def numerator (z : Record) (m d : Nat) := close m d 0 (z.Q m)
def denominator (z : Record) (m d : Nat) := close m d 1 (z.P m)

theorem fraction (s : Schedule hb x r) (len : 1<width hb x) :
    let z := record hb x r
    let m := 2^r
    let d := width hb x
    numerator z m d = b*denominator z m d := by
  let d := width hb x
  let t := (d+1)/2
  let j := d-1-t
  have a : 1<d := len
  have h : t<d := by unfold t;omega
  have k : j<t := by unfold j t;omega
  have eq : finalSum hb x r t=finalSum hb x r j := reflect s h
  have formula (i : Nat) (ok : i<d) :=
    term (Y:=finalSum hb x r) (P:=(record hb x r).P (2^r)) (Q:=(record hb x r).Q (2^r))
      (m:=2^r) (outer s).1 (fun _ l => recurrence s l) ok
  have f := formula t h
  have g := congrArg (((2^r:Nat):Int)^(t-j)*·) (formula j (by omega))
  rw [←Int.mul_assoc,←Int.pow_add,show t-j+j=t by omega,←eq,f] at g
  dsimp only [numerator,denominator,close]
  unfold j t d at g
  grind -verbose

theorem unit (s : Schedule hb x r) (len : 1<width hb x) :
    ∃ k : Int, denominator (record hb x r) (2^r) (width hb x) = 1+((2^r:Nat):Int)*k := by
  let d := width hb x
  let t := (d+1)/2
  let j := d-1-t
  have a : 1<d := len
  have k : j<t := by unfold j t;omega
  obtain ⟨u,eq⟩ := preserve _ (outer s).2 t
  refine ⟨u-((2^r:Nat):Int)^(t-j-1)*solve (2^r) 1 ((record hb x r).P (2^r)) j,?_⟩
  change solve (2^r) 1 _ t-((2^r:Nat):Int)^(t-j)*solve (2^r) 1 _ j=_
  conv => lhs; rhs; lhs; rw [show t-j=t-j-1+1 by omega,Int.pow_succ]
  rw [eq]
  grind -verbose

theorem nonzero (s : Schedule hb x r) (len : 1<width hb x) (delay : 0<r) :
    denominator (record hb x r) (2^r) (width hb x) ≠ 0 := by
  obtain ⟨k,eq⟩ := unit s len
  have lim : 2≤2^r := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤r from delay)
  have h : (2:Int)≤((2^r:Nat):Int) := by omega
  rcases (show k<0 ∨ 0≤k by omega) with z|z
  · have e := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega)
      (show 0≤((2^r:Nat):Int) by omega)
    rw [Int.mul_neg_one] at e
    omega
  · have e := Int.mul_nonneg (show 0≤((2^r:Nat):Int) by omega) z
    omega

theorem recover (s : Schedule hb x r) (len : 1<width hb x) (delay : 0<r) :
    let z := record hb x r
    let d := width hb x
    numerator z (2^r) d / denominator z (2^r) d = (b:Int) := by
  dsimp only
  have h := fraction s len
  dsimp only at h
  rw [h,Int.mul_ediv_cancel _ (nonzero s len delay)]

#print axioms recover
end RecoverBase
