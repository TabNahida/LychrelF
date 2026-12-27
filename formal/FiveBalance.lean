import FiveColumns

/-! Remove the carry variables from a five-place shift and optimize
over the remaining small parameters. -/
namespace SmallShift
namespace Five
set_option maxHeartbeats 4200000
variable {b m k a c d e f g H J y z n t : Nat}
variable (v : Five b m k a c d e f g H J y z)
include v

theorem balance :
    b*(m*(2-f))+2*m*e+2=b*(2*a+e)+2*m*m*(2-f)+k := by
  obtain ⟨le,w⟩ := v.regular
  obtain ⟨no,same⟩ := v.quiet
  have p := v.partialSum
  have q := v.out
  have h := congrArg (m*·) v.inner
  rw [no,←same] at p
  grind -verbose

theorem parameters :
    ∃ n, 0<n ∧ n+2*a+e=m*(2-f) ∧
      m*n*(k-2)+n*a=(k-2)+4*m*a := by
  have h := v.balance
  have sz := v.big
  have ok := v.v
  have large := v.two
  have bit := v.u
  have e1 := Nat.mul_le_mul_left (2*m) bit
  have l := Nat.mul_le_mul_left (2*m*m) (show 1≤2-f by omega)
  have t := Nat.mul_le_mul_left (2*m) sz
  rw [Nat.mul_one] at e1 l
  rw [Nat.mul_assoc (2*m) m] at l
  have pos : 2*a+e<m*(2-f) := by
    by_cases k : m*(2-f)≤2*a+e
    · have := Nat.mul_le_mul_left b k
      rw [←Nat.mul_assoc (2*m) m] at l
      omega
    omega
  let n := m*(2-f)-(2*a+e)
  have eq : n+2*a+e=m*(2-f) := by unfold n;omega
  refine ⟨n,by unfold n;omega,eq,?_⟩
  have a1 := congrArg (b*·) eq
  have a2 := congrArg (2*m*·) eq
  have bk := v.size
  rw [Nat.mul_sub_left_distrib]
  have red : m*n*k + n*a+2 = k+4*m*a+m*n*2 := by grind -verbose
  have lo := Nat.mul_le_mul_left (m*n) large
  omega

theorem shortBit (off : f=0) : k≤3 ∧ b<4*m := by
  have h := v.inner
  have small := v.near
  have eq := v.size
  rw [off,Nat.sub_zero] at h
  have ub : b<4*m := by omega
  by_cases wide : 4≤k
  · have := Nat.mul_le_mul_left m wide
    omega
  omega

theorem firstBound (off : f=1) (ne : 2≤n) (size : n+2*a+e=m*(2-f))
    (eq : m*n*(k-2)+n*a=(k-2)+4*m*a) :
    k≤m ∧ a+1≤m/2 := by
  rw [off,show 2-1=1 by decide,Nat.mul_one] at size
  have ma := v.big
  have large := v.two
  have c1 := Nat.mul_le_mul_right (k-2) (Nat.mul_le_mul_left m ne)
  have c2 := Nat.mul_le_mul_right a ne
  have low : a+1≤m/2 := by omega
  refine ⟨?_,low⟩
  by_cases bad : m<k
  · have lt := Nat.mul_le_mul_left (2*m-1) (show m-1≤k-2 by omega)
    have aa := Nat.mul_le_mul_left (2*m-1) (show 2*a≤m-2 by omega)
    have strict := Nat.mul_lt_mul_of_pos_left (show m-2<m-1 by omega)
      (show 0<2*m-1 by omega)
    have z : (2*m-1)*(k-2)≤(2*m-1)*(2*a) := by
      rw [Nat.mul_comm (2*m-1) (k-2),Nat.mul_comm (2*m-1) (2*a),
          Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib (2*a)]
      rw [show (k-2)*(2*m)=m*2*(k-2) by ac_rfl,show 2*a*(2*m)=4*m*a by grind -verbose]
      omega
    omega
  omega

theorem oneBound (even : m%2=0) (off : f=1) (size : 1+2*a+e=m*(2-f))
    (eq : m*1*(k-2)+1*a=(k-2)+4*m*a) :
    (m=2 ∧ k=2 ∧ b=4) ∨ (m=4 ∧ k=7 ∧ b=29) := by
  have bit := v.u
  have base := v.size
  have ma := v.big
  have large := v.two
  rw [off,show 2-1=1 by decide,Nat.mul_one] at size
  have p : m=2*a+2 := by omega
  rw [Nat.mul_one,Nat.one_mul,Nat.mul_sub_left_distrib m] at eq
  have lo := Nat.mul_le_mul_left m large
  have d : m*k+a+2=2*m+k+4*m*a := by omega
  have t : m*(4*m)+2*k=2*m*k+5*m+2 := by grind -verbose
  have lim : m≤4 := by
    have h : ((m:Int)-1)*(4*m-2*k-1)=3 := by
      have g := congrArg (fun x : Nat => (x:Int)) t
      simp only [Int.natCast_add,Int.natCast_mul] at g
      grind -verbose
    by_cases hi : 1≤4*(m:Int)-2*k-1
    · have l := Int.mul_le_mul_of_nonneg_left hi (show 0≤(m:Int)-1 by omega)
      rw [h,Int.mul_one] at l
      omega
    have l := Int.mul_le_mul_of_nonneg_left (show 4*(m:Int)-2*k-1≤0 by omega)
      (show 0≤(m:Int)-1 by omega)
    rw [h,Int.mul_zero] at l
    omega
  rcases (show m=2 ∨ m=4 by omega) with m2|m4
  · rw [m2] at base t;omega
  · rw [m4] at base t;omega

end Five
end SmallShift
