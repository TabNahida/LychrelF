import DecimalRun

/-! Observe the first three sums of opposite digits. The only information
    supplied by deeper digits is the incoming high carry e at depth three. -/
namespace FourPhase

structure Triple where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

namespace Triple
def Good (v : Triple) : Prop := 1 ≤ v.a ∧ v.a < 19 ∧ v.b < 19 ∧ v.c < 19

def hi₂ (v : Triple) (e : Nat) := (v.c+e)/10
def hi₁ (v : Triple) (e : Nat) := (v.b+v.hi₂ e)/10
def inc (v : Triple) (e : Nat) := (v.a+v.hi₁ e)/10

def move (v : Triple) (e : Nat) : Triple :=
  let a := v.a + v.hi₁ e
  let b := v.b + v.hi₂ e
  let c := v.c + e
  let t := v.b + v.a/10
  if v.inc e = 0 then
    ⟨v.a%10+a%10, t%10+b%10, (v.c+t/10)%10+c%10⟩
  else
    ⟨v.a%10+1, t%10+a%10, (v.c+t/10)%10+b%10⟩

def read (x y : Nat → Nat) : Triple := ⟨x 0+y 0,x 1+y 1,x 2+y 2⟩

theorem good {x y : Nat → Nat} (digits : ∀ j, x j < 10 ∧ y j < 10) (pos : 0 < y 0) :
    (read x y).Good := by
  have := digits 0
  have := digits 1
  have := digits 2
  unfold Good read
  dsimp
  omega

/-- Common bridge for an actual addition and an infinite two-ended tape. -/
theorem bridge {x y c h u v : Nat → Nat}
    (bits : ∀ j, h j ≤ 1) (first : c 0 = 0)
    (digits : ∀ j, u j < 10 ∧ v j < 10)
    (low : ∀ j, j < 3 → x j+y j+c j = 10*c (j+1)+u j)
    (high : ∀ j, j < 3 → x j+y j+h (j+1) = 10*h j+v (j+h 0))
    (inserted : h 0 = 1 → v 0 = 1) :
    (read x y).inc (h 3) = h 0 ∧ (read x y).move (h 3) = read u v := by
  have l₀ := low 0 (by decide)
  have l₁ := low 1 (by decide)
  have l₂ := low 2 (by decide)
  have d₀ := high 0 (by decide)
  have d₁ := high 1 (by decide)
  have d₂ := high 2 (by decide)
  have m₀ := digits 0
  have m₁ := digits 1
  have m₂ := digits 2
  have m₃ := digits 3
  have k := bits 0
  simp only [show 0+1=1 by decide,show 1+1=2 by decide,show 2+1=3 by decide] at *
  unfold move inc hi₁ hi₂ read
  dsimp
  by_cases t : h 0 = 0
  · rw [t] at d₀ d₁ d₂
    simp only [Nat.add_zero] at d₀ d₁ d₂
    rw [ite_eq_left (by omega)]
    simp only [Triple.mk.injEq]
    omega
  · have t₁ : h 0 = 1 := by omega
    have := inserted t₁
    rw [t₁] at d₀ d₁ d₂
    simp only [show 0+1=1 by decide,show 1+1=2 by decide,show 2+1=3 by decide] at d₀ d₁ d₂
    rw [ite_eq_right (by omega)]
    simp only [Triple.mk.injEq]
    omega

end Triple
namespace Tape
variable (r : Tape) (t : Int)
def view (t : Int) := Triple.read (r.x t) (r.y t)
theorem sum_step :
    (r.view t).inc (r.h t 3) = r.bit t ∧
      (r.view t).move (r.h t 3) = r.view (t+1) :=
  Triple.bridge (c:=r.c t) (fun j => (r.bits t j).2) (r.first t).1 (r.digits (t+1))
    (fun j _ => r.low t j) (fun j _ => r.high t j) (r.inserted t)

theorem sum_good : (r.view t).Good := Triple.good (r.digits t) (r.first t).2

theorem sum_period {p g : Nat} (z : r.Cycle p g) : r.view (t+p) = r.view t := by
  simp only [view,Triple.read,z.low t,z.high t]
end Tape
#print axioms FourPhase.Triple.bridge
#print axioms FourPhase.Tape.sum_step
end FourPhase
