import DecimalColumn
import DecimalReturn

/-!
A sufficient local hypothesis for the obstruction. Input and output of each
phase are actual positive integers related by ordinary reverse-and-add.
Three agreeing pairs around a common depth suffice. Between these pairs
the intervening digits may vary arbitrarily.
-/
namespace FourPhase

structure Ends where
  x : Int → Nat → Nat
  y : Int → Nat → Nat
  d : Int → Nat
  w : Nat
  high : ∀ t, 0 < y t 0
  constant : ∀ t j, w ≤ j → x t j = d t ∧ y t j = d t

namespace Ends
variable (s : Ends) (t : Int)

def Fits (t : Int) (n : Nat) : Prop :=
  2*(s.w+3) ≤ (dec n).length ∧ ∀ j, j ≤ s.w+2 →
    atPos (dec n) j = s.x t j ∧ atPos (dec n).reverse j = s.y t j

def count (δ : Int → Nat) (t : Int) : Nat → Nat
  | 0 => 0
  | n+1 => δ t + count δ (t+1) n

structure Match (n δ : Int → Nat) : Prop where
  input : ∀ t, s.Fits t (n t)
  output : ∀ t, s.Fits (t+1) (next (n t))
  bit : ∀ t, δ t ≤ 1
  length : ∀ t, (dec (next (n t))).length = (dec (n t)).length + δ t

variable {s : Ends} {n δ : Int → Nat}

def lo (n : Int → Nat) (t : Int) (j : Nat) := carry (dec (n t)) j
def hi (n : Int → Nat) (t : Int) (j : Nat) := carry (dec (n t)) ((dec (n t)).length-j)

theorem bound (z : s.Match n δ) (j : Nat) :
    s.x t j < 10 ∧ s.y t j < 10 := by
  have a (i : Nat) (h : i ≤ s.w+2) : s.x t i < 10 ∧ s.y t i < 10 := by
    obtain ⟨u,v⟩ := (z.input t).2 i h
    rw [←u,←v]
    exact ⟨small _ _,small _ _⟩
  by_cases h : j ≤ s.w+2
  · exact a _ h
  · have := a s.w (by omega)
    have := s.constant t s.w (Nat.le_refl _)
    have := s.constant t j (by omega)
    omega

theorem top (z : s.Match n δ) :
    hi n t 0 = δ t ∧ (δ t = 1 → s.y (t+1) 0 = 1) := by
  have p := (z.output t).2 0 (by omega)
  have h := terminal (n t) (z.bit t) (z.length t) (by rw [p.2]; exact s.high _)
  rw [← p.2]
  exact h

theorem at_low (z : s.Match n δ) {j : Nat} (h : j ≤ s.w+1) :
    s.x t j + s.y t j + lo n t j = 10*lo n t (j+1) + s.x (t+1) j := by
  have u := (z.input t).2 j (by omega)
  have v := (z.output t).2 j (by omega)
  rw [←u.1,←u.2,←v.1]
  exact column (n t) j

theorem at_high (z : s.Match n δ) {j : Nat} (h : j ≤ s.w+1) :
    s.x t j + s.y t j + hi n t (j+1) = 10*hi n t j + s.y (t+1) (j+δ t) := by
  have L := (z.input t).1
  have M := z.length t
  have := z.bit t
  have u := (z.input t).2 j (by omega)
  have v := (z.output t).2 (j+δ t) (by omega)
  rw [←u.1,←u.2,←v.2,reflected _ (by omega),reflected _ (by omega)]
  let a := (dec (n t)).length-1-j
  have eq := column (n t) a
  have ax : a+j+1 = (dec (n t)).length := by unfold a; omega
  rw [reflected _ (by omega), show (dec (n t)).length-1-a = j by omega] at eq
  unfold hi
  rw [show (dec (next (n t))).length-1-(j+δ t) = a by omega,
      show (dec (n t)).length-(j+1) = a by omega,show (dec (n t)).length-j = a+1 by omega,
      Nat.add_comm (atPos (dec (n t)) j)]
  exact eq

theorem fixed_carries (z : s.Match n δ) :
    lo n t (s.w+2) = lo n t (s.w+1) ∧ hi n t (s.w+1) = hi n t s.w := by
  have a := at_low t z (j:=s.w) (by omega)
  have b := at_low t z (j:=s.w+1) (by omega)
  have c := at_high t z (j:=s.w) (by omega)
  have d := at_high t z (j:=s.w+1) (by omega)
  have low (j : Nat) : lo n t j ≤ 1 := bit_bound _ _
  have high (j : Nat) : hi n t j ≤ 1 := bit_bound _ _
  rw [show s.w+1+1 = s.w+2 by omega] at b d
  have := low s.w
  have := low (s.w+1)
  have := high (s.w+1)
  have := high (s.w+2)
  have := s.constant t s.w (Nat.le_refl _)
  have := s.constant t (s.w+1) (by omega)
  have := bound (t+1) z s.w
  have := bound (t+1) z (s.w+1)
  have := bound (t+1) z (s.w+δ t)
  have := bound (t+1) z (s.w+1+δ t)
  omega

def tape (z : s.Match n δ) : Tape where
  x := s.x
  y := s.y
  d := s.d
  width := s.w
  c := fun t j => lo n t (min j (s.w+1))
  h := fun t j => hi n t (min j s.w)
  digits := fun t => bound t z
  bits := fun _ _ => ⟨bit_bound _ _,bit_bound _ _⟩
  first := fun t => ⟨rfl,s.high t⟩
  low := by
    intro t j
    by_cases e : j ≤ s.w
    · rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
      exact at_low t z (by omega)
    · have a := at_low t z (j:=s.w+1) (by omega)
      rw [show s.w+1+1 = s.w+2 by omega,(fixed_carries t z).1] at a
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
      have := s.constant t j (by omega)
      have := s.constant t (s.w+1) (by omega)
      have := s.constant (t+1) j (by omega)
      have := s.constant (t+1) (s.w+1) (by omega)
      omega
  high := by
    intro t j
    rw [Nat.min_eq_left (show 0 ≤ s.w by omega),(top t z).1]
    by_cases e : j < s.w
    · rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
      exact at_high t z (by omega)
    · have a := at_high t z (j:=s.w) (by omega)
      rw [(fixed_carries t z).2] at a
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
      have := s.constant t j (by omega)
      have := s.constant t s.w (by omega)
      have := s.constant (t+1) (j+δ t) (by omega)
      have := s.constant (t+1) (s.w+δ t) (by omega)
      omega
  inserted := by
    intro t u
    exact (top t z).2 ((top t z).1.symm.trans u)
  middle := s.constant

structure Returns (s : Ends) (p g : Nat) : Prop where
  pos : 0 < p
  low : ∀ t j, s.x (t+p) j = s.x t j
  high : ∀ t j, s.y (t+p) j = s.y t j
  links : ∃ n δ : Int → Nat, s.Match n δ ∧ ∀ t, count δ t p = g

theorem counting (z : s.Match n δ) (k : Nat) :
    (tape z).growth t k = count δ t k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Tape.growth, count, ih]
    exact congrArg (· + count δ (t+1) k) (top t z).1

theorem necessary {p g : Nat} (h : s.Returns p g) : ∃ r : Tape, r.Cycle p g := by
  obtain ⟨n,δ,z,a⟩ := h.links
  exact ⟨tape z,h.pos,h.low,h.high,fun t => (counting t z p).trans (a t)⟩

theorem growth_limit {p g : Nat} (h : s.Returns p g) :
    p ≤ 4*g ∧ (p = 4*g → g%9 = 0) := by
  obtain ⟨r,c⟩ := necessary h
  exact ⟨r.lower_growth c, fun eq => r.quarter (g:=g) (eq ▸ c)⟩

theorem no_48 (s : Ends) : ¬ s.Returns 48 12 :=
  fun h => (by decide : 12%9 ≠ 0) ((growth_limit h).2 rfl)

#print axioms FourPhase.Ends.fixed_carries
#print axioms FourPhase.Ends.necessary
#print axioms FourPhase.Ends.growth_limit
#print axioms FourPhase.Ends.no_48
end Ends
end FourPhase
