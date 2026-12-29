import SignalLabel

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

variable {u₁' u₂' : Nat → Nat → Nat}

def linear (x : Nat → Int) (i : Nat) := A*x i-B*x (i+1)

theorem escape (e : ∀ i, 2*linear x i<A-B) (p : 0<x i) :
    (n : Int) < x (i+n) := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    have r := e (i+n)
    unfold linear at r
    rw [show A=15155711885840711887280128 by decide,
        show B=476837158203125 by decide] at r
    rw [←Nat.add_assoc]
    omega

theorem no_escape (e : ∀ i, 2*linear x i<A-B)
    (p : ∀ i, x i≤a) (i : Nat) : x i≤0 := by
  by_cases h : 0<x i
  · have y := escape (n:=a.toNat) e h
    have g := p (i+a.toNat)
    omega
  omega

theorem bounded_kernel (e : ∀ i, -(A-B)<2*linear x i ∧ 2*linear x i<A-B)
    (p : ∀ i, -a≤x i ∧ x i≤a) (i : Nat) : x i=0 := by
  have h := no_escape (fun i => (e i).2) (fun i => (p i).2) i
  have y := no_escape (x:=fun j => -x j) (a:=a) (fun j => by
    have r := (e j).1
    simp only [linear,Int.mul_neg] at r ⊢
    omega) (fun j => by have := p j; omega) i
  omega

/-- Equality modulo the block polynomial acting on bounded integer
sequences. This implication does not assume periodicity, even eventually. -/
theorem coding (p : ∀ i, Tape 1 (u₁' i)) (q : ∀ i, Tape 1 (u₂' i)) :
    (∃ a : Int, ∃ x : Nat → Int,
       (∀ i, -a≤x i ∧ x i≤a) ∧ ∀ i, linear x i=label (u₁' i)-label (u₂' i)) ↔
    ∀ i, Matches 1 (u₁' i) (u₂' i) := by
  constructor
  · rintro ⟨a,x,h,g⟩
    have k : ∀ i, x i=0 := bounded_kernel (fun i => by
      rw [g i]
      have s := compressed (p i)
      have r := compressed (q i)
      omega) h
    intro i
    apply (label_exact (p i) (q i)).mp
    have t := g i
    rw [linear,k,k,Int.mul_zero,Int.mul_zero] at t
    omega
  intro r
  exact ⟨0,fun _ => 0,fun _ => by simp,fun i => by
    simp [linear,(label_exact (p i) (q i)).mpr (r i)]⟩

end DecimalSignal
