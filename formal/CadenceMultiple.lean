import CadencePascal

/-! Lifting a first difference through an odd power. The cyclic group
count and the coefficient denominator may have common factors. -/
namespace Cadence.Pascal
set_option maxHeartbeats 4500000

def tri : Nat → Int
 | 0 => 0
 | n+1 => tri n + n

theorem triangle (n : Nat) : 2 * tri n = (n:Int)*(n-1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri,Int.natCast_succ]
    grind

namespace Near
variable {p k : Nat} {t c : Int}

theorem sum (h : Near p t c k) (ht : (p:Int) ∣ t) (x : Row) (i n : Nat) :
    (p:Int)*p ∣ total t x k n i - n*x i - tri n*k*t*prev x i := by
  induction n with
  | zero => simp [tri,total]
  | succ n ih =>
    obtain ⟨a,e⟩ := ih
    obtain ⟨b,u⟩ := h.first ht x i n
    rw [total,tri,Int.natCast_succ]
    exact ⟨a+b,by grind⟩

theorem grouped (h : Near p t c k) (ht : (p:Int) ∣ t)
    (odd : ∃ z : Int, (p:Int) = 2*z+1) (x : Row) :
    ∃ y : Row, total t x k p = fun i => (p:Int)*x i + (p:Int)*p*y i := by
  obtain ⟨z,e⟩ := odd
  have tr : tri p = p*z := by
    have hv := triangle p
    rw [show (p:Int)-1 = 2*z by omega,show (p:Int)*(2*z)=2*(p*z) by ac_rfl] at hv
    omega
  have res (i : Nat) : (p:Int)*p ∣ total t x k p i - p*x i := by
    obtain ⟨a,ha⟩ := h.sum ht x i p
    obtain ⟨v,hv⟩ := ht
    rw [tr] at ha
    refine ⟨a+z*k*v*prev x i,?_⟩
    grind
  refine ⟨fun i => (total t x k p i - p*x i)/(p*p),?_⟩
  funext i
  dsimp only
  rw [Int.mul_ediv_cancel' (res i)]
  omega

theorem next (h : Near p t k k) (ht : (p:Int) ∣ t)
    (odd : ∃ z : Int, (p:Int) = 2*z+1) : Near p t (k*p : Nat) (k*p) := by
  intro x i
  obtain ⟨y,hy⟩ := h.grouped ht odd x
  obtain ⟨a,ha⟩ := h x i
  obtain ⟨b,hb⟩ := h y i
  rw [←telescope,hy,linear,Int.natCast_mul]
  refine ⟨a+prev y i+p*b,?_⟩
  grind

theorem multiple (h : Near p t k k) (ht : (p:Int) ∣ t) (m : Nat) :
    Near p t k (k*m) := by
  intro x i
  induction m with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h (run t x (k*n)) i
    have hp : (p:Int) ∣ prev (run t x (k*n)) i - prev x i := by
      cases i with
      | zero => simp [prev]
      | succ i => exact Int.dvd_trans ht (constant t x (k*n) i)
    obtain ⟨v,hv⟩ := hp
    rw [Nat.mul_succ,append,Int.natCast_add]
    exact ⟨a+b+v,by grind⟩

theorem power (ht : (p:Int) ∣ t) (odd : ∃ z : Int, (p:Int) = 2*z+1)
    (n : Nat) : Near p t ((p:Int)^n) (p^n) := by
  rw [← Int.natCast_pow]
  induction n with
  | zero => simpa using (one (p:=p) (t:=t))
  | succ n ih =>
    rw [Nat.pow_succ]
    exact ih.next ht odd

theorem cover (ht : (p:Int) ∣ t) (odd : ∃ z : Int, (p:Int) = 2*z+1)
    {n g : Nat} (div : p^n ∣ g) : Near p t ((p:Int)^n) g := by
  obtain ⟨m,rfl⟩ := div
  rw [← Int.natCast_pow]
  have h := power ht odd n
  rw [← Int.natCast_pow] at h
  exact h.multiple ht m

end Near
end Cadence.Pascal
