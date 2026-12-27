import FifthFork

/-!
Bit equations for a pair of opposite digits along a quiet interval,
followed by a length increase. All the arithmetic is over naturals.
The signed correction of the bit machine is stored with an offset of 3.
-/
namespace MersenneRate.Cap
open FourPair
set_option maxHeartbeats 2000000
variable {b t r P C B x y u v z S T a f h d i j k l m n : Nat}
variable {p q : Port} {X Y : Frame}

theorem lane_sum (w : Lane b x u t a f h d) :
    u+b*(a+d)=2^t*x+(h+f) := by
  induction w with
  | nil => simp
  | @snoc v u t a f h d k l j m prev step ih =>
    have twice := congrArg (fun e : Nat => 2*e) ih
    have eq := step.2
    simp only [Nat.mul_add, Nat.mul_left_comm b 2, Nat.pow_succ,
      Nat.mul_comm (2^t) 2, Nat.mul_assoc] at twice ⊢
    omega

/-- The equation holds for a whole quiet interval or any suffix of it. -/
theorem high_sum (w : Lane b x u t a f h d) (e : z+b*i=u+j) :
    z+(b+1)*(a+d+i)=2^t*x+(a+d+i+h+f+j) := by
  have eq := lane_sum w
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at eq ⊢
  omega

theorem offset (base : b+1=P*C) (hz : z<b) (ht : T<4*P)
    (e : z+(b+1)*S=P*x+T) :
    ∃ v, v<C+3 ∧ x+3=C*S+v ∧ z+3*P=P*v+T := by
  rw [base,Nat.mul_assoc] at e
  have low : C*S≤x+3 := by
    apply Nat.le_of_not_lt
    intro h
    have m := Nat.mul_le_mul_left P (show x+4≤C*S by omega)
    rw [Nat.mul_add,Nat.mul_comm P 4] at m
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le low
  have aux := congrArg (fun y => P*y) hv
  simp only [Nat.mul_add,Nat.mul_comm P 3] at aux
  have high : v<C+3 := by
    apply Nat.lt_of_not_ge
    intro h
    have m := Nat.mul_le_mul_left P (show C+3≤v by omega)
    rw [Nat.mul_add,Nat.mul_comm P 3] at m
    omega
  exact ⟨v,high,hv,by omega⟩

/-- Two digit outputs, a new sum, and the bounded initial carry for x. -/
theorem pair_eq (w : Pair b t x y p q) (base : b+1=2^t*C) :
    ∃ v R, v<C+3 ∧ R<b ∧ q.z<b ∧
      x+3=C*(p.a+q.f+p.i)+v ∧
      q.z+3*2^t=2^t*v+(p.a+q.f+p.i+q.a+p.f+q.i) ∧
      R+q.i+b*q.j=q.z+p.j+b*p.i ∧ y=p.z+R := by
  have bits := w.bounds
  obtain ⟨hz,cap,low⟩ := w.cap
  obtain ⟨u,lane,gate,ey,ez⟩ := w
  have eq := high_sum lane ez
  obtain ⟨v,small,init,out⟩ := offset base hz (by omega) eq
  exact ⟨v,y-p.z,small,by omega,hz,init,out,by omega,by omega⟩

def Allowed (b s y : Nat) : Prop :=
  (s=1 ∧ (y≤3 ∨ y+1=b)) ∨ (s=2 ∧ 1≤y ∧ y≤7) ∨ (s=3 ∧ y+1=b)

/-- Necessary second sums. The extra lower bound comes from growth. -/
theorem restricted (w : Edge b r X Y) (band : Band b r) (ge : X.s≤X.q+1) :
    Allowed b X.s X.q := by
  obtain ⟨t,p,shape,_⟩ := w.shape band
  unfold Allowed
  rcases shape with ⟨_,_,_,_⟩|⟨pace,turn⟩
  · omega
  · have := turn.low band pace
    unfold Pace at pace
    omega

theorem loBit (A k : Nat) (ok : k≤1) :
    (2*A+k)%2^(t+1)=2*(A%2^t)+k := by
  have m := Nat.mod_add_div A (2^t)
  have small := Nat.mod_lt A (Nat.two_pow_pos t)
  rw [show 2*A+k=(2*(A%2^t)+k)+2^(t+1)*(A/2^t) by
        rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,Nat.mul_assoc];omega]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  rw [Nat.pow_succ]
  omega

theorem suffix (w : Lane b x u t a f h d) (le : k≤t) :
    ∃ y, Lane b y u k (a%2^k) (f%2^k) (h%2^k) (d%2^k) := by
  induction w generalizing k with
  | nil =>
    have : k=0 := by omega
    subst k
    simp
    exact ⟨_,.nil _⟩
  | @snoc v u t a f h d A F H D prev step ih =>
    cases k with
    | zero =>
      simp [Nat.mod_one]
      exact ⟨_,.nil _⟩
    | succ k =>
      obtain ⟨y,tail⟩ := ih (show k≤t by omega)
      obtain ⟨e1,e2,e3,e4⟩ := step.bits
      rw [loBit a _ e1,loBit f _ e2,loBit h _ e3,loBit d _ e4]
      exact ⟨_,tail.snoc step⟩

/-- The first bits are the column carries at the start of the interval. -/
theorem first (w : Lane b x u (t+1) a f h d) :
    ∃ y, Cell b x y (a/2^t) (f/2^t) (h/2^t) (d/2^t) := by
  induction t generalizing u a f h d with
  | zero =>
    obtain ⟨v,A,F,H,D,k,l,j,m,p,e,s⟩ := w.last
    cases p
    exact ⟨_,by simpa [s.1,s.2.1,s.2.2.1,s.2.2.2] using e⟩
  | succ t ih =>
    obtain ⟨v,A,F,H,D,k,l,j,m,p,e,s⟩ := w.last
    have hi (A k : Nat) (ok : k≤1) : (2*A+k)/2^(t+1)=A/2^t := by
      rw [Nat.pow_succ,Nat.mul_comm (2^t) 2,←Nat.div_div_eq_div_mul]
      rw [show (2*A+k)/2=A by omega]
    obtain ⟨a1,a2,a3,a4⟩ := e.bits
    rw [s.1,s.2.1,s.2.2.1,s.2.2.2,hi A _ a1,hi F _ a2,hi H _ a3,hi D _ a4]
    exact ih p

end MersenneRate.Cap
