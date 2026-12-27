import AltMatrix

/-! Once the first five free positions have been used, each
subsequent pair multiplies the vector by three or four. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 7000000
variable {a h : Kind} {q n r j : Nat} {f g : Vec}

def Scales (r : Nat) (f g : Vec) := ∀ p,p<4 → f p=g p*r

theorem Scales.step (e : Scales r f g) (k : Kind) :
    Scales r (times k f) (times k g) := by
  intro p hp
  unfold times
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  have mul (b : Bool) (x : Nat) : (if b then x else 0)*r=if b then x*r else 0 := by
    cases b <;> simp
  simp only [Nat.add_mul,mul]

theorem power (base : Scales r (weight a h q 7) (weight a h q 5))
    (j : Nat) : Scales (r^j) (weight a h q (5+2*j)) (weight a h q 5) := by
  induction j with
  | zero => intro p _;simp
  | succ j ih =>
    have w := (ih.step h).step a
    intro p hp
    rw [show 5+2*(j+1)=5+2*j+1+1 by omega,weight,weight,w p hp]
    change weight a h q 7 p*r^j=_
    rw [base p hp,Nat.mul_assoc,Nat.pow_succ']

theorem verifyScale : Scales 3 (weight .low .mid 2 7) (weight .low .mid 2 5) ∧
    Scales 3 (weight .mid .high 2 7) (weight .mid .high 2 5) ∧
    Scales 3 (weight .low .mid 0 7) (weight .low .mid 0 5) ∧
    Scales 3 (weight .mid .high 1 7) (weight .mid .high 1 5) ∧
    Scales 4 (weight .mid .mid 2 7) (weight .mid .mid 2 5) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro p hp <;>
    rcases show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by omega with rfl|rfl|rfl|rfl <;> decide +kernel

def bottom : Nat → Nat
  | 0 => 1
  | 1 => 1
  | t+2 => 4*3^t
def inner : Nat → Nat
  | 0 => 0
  | 1 => 2
  | t+2 => 8*4^t
def upper : Nat → Nat
  | 0 => 0
  | 1 => 1
  | t+2 => 3*3^t
def low4 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | t+2 => 3^t
def high4 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | t+2 => 6*3^t

theorem values (t : Nat) :
    weight .low .mid 2 (2*t+1) 2=bottom t ∧
    weight .mid .mid 2 (2*t+1) 2=inner t ∧
    weight .mid .high 2 (2*t+1) 2=upper t ∧
    weight .low .mid 0 (2*t+1) 3=low4 t ∧
    weight .mid .high 1 (2*t+1) 1=high4 t := by
  cases t with
  | zero => decide +kernel
  | succ t =>
    cases t with
    | zero => decide +kernel
    | succ j =>
      obtain ⟨f,g,s,h,a⟩ := verifyScale
      rw [show 2*(j+1+1)+1=5+2*j by omega,
          power f j 2 (by decide),power a j 2 (by decide),power g j 2 (by decide),
          power s j 3 (by decide),power h j 1 (by decide)]
      rw [bottom,inner,upper,low4,high4]
      rw [show weight .low .mid 2 5 2=4 by decide +kernel,
          show weight .mid .mid 2 5 2=8 by decide +kernel,
          show weight .mid .high 2 5 2=3 by decide +kernel,
          show weight .low .mid 0 5 3=1 by decide +kernel,
          show weight .mid .high 1 5 1=6 by decide +kernel,Nat.one_mul]
      simp

#print axioms values
end Ribbon.Farey.AltCount
