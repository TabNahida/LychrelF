import EarlyStream

/-! A run of four successive visits, with no growth during the
three intervening additions, is a binary palindrome followed by
three carry-free doublings. -/
namespace FourPhase.Early
open Orbit Prefix
abbrev n2 (n : Nat) := next (next n)
abbrev n3 (n : Nat) := next (n2 n)
abbrev n4 (n : Nat) := next (n3 n)
abbrev n5 (n : Nat) := next (n4 n)
abbrev n6 (n : Nat) := next (n5 n)
abbrev n7 (n : Nat) := next (n6 n)
abbrev n8 (n : Nat) := next (n7 n)

def Clean (n : Nat) := hit (next n) = 1 ∧ δ n = 0
def Four (n : Nat) := hit n = 1 ∧ Clean n ∧ Clean (next n) ∧ Clean (n2 n)

variable {n : Nat}

theorem later (p : 0 < n) : 0 < next n := by unfold next; omega

theorem pure {w : Seq} (p : 0 < n) (e : q n = w) (l : ∀ j, w j < 10) :
    Clean n ∧ x (next n) = w := by
  obtain ⟨h,r,d⟩ := no_carry p (by rw [e]; exact l)
  exact ⟨⟨h,d⟩,r.trans e⟩

theorem at_four (p : 0 < n) (h : Four n) :
    Bits (x n) ∧ q (n3 n) = scale 16 (x n) := by
  obtain ⟨a,b,c,d⟩ := h
  have e := flat p b.1 b.2
  have f := flat (later p) c.1 c.2
  have g := flat (later (later p)) d.1 d.2
  rw [double a] at e
  rw [double b.1,e] at f
  rw [double c.1,show x (n2 n) = _ from f] at g
  have eq : x (n3 n) = scale 8 (x n) := by
    rw [show x (n3 n) = _ from g]
    funext j; unfold scale; omega
  constructor
  · intro j
    have u : x (n3 n) j < 10 := small ..
    rw [eq] at u
    unfold scale at u
    omega
  · rw [double (n:=n3 n) d.1,eq]
    funext j; unfold scale; omega

theorem four_of_bits (p : 0 < n) (h : hit n = 1) (digits : Bits (x n)) : Four n := by
  have a := pure p (double h) (fun j => by unfold scale; have := digits j; omega)
  have e := double a.1.1
  rw [a.2] at e
  have b := pure (later p) e (fun j => by unfold scale; have := digits j; omega)
  have f := double b.1.1
  rw [b.2] at f
  have c := pure (later (later p)) f (fun j => by unfold scale; have := digits j; omega)
  exact ⟨h,a.1,b.1,c.1⟩

theorem front_one (p : 0 < n) (h : hit n = 1) (b : Bits (x n)) : x n 0 = 1 := by
  have a := leading p
  rw [←symmetric h] at a
  have := b 0
  omega

theorem run_shift {k : Nat} {f : Seq} (p : 0 < n) (l : 1 ≤ k) (u : k ≤ 9)
    (b : Bits f) (z : f 0 = 1) (e : q n = scale (9+k) f) :
    q (next n) = scale k (adj f) := by
  have v := fixed (n:=n) b (fun j => by
    rw [e]; unfold scale
    rcases (show f j=0 ∨ f j=1 by have := b j; omega) with a|a <;> simp [a] <;> omega)
  have s := v.shift p z (w:=scale k f) (by
    intro j
    rw [e]
    exact Nat.add_mul ..)
  rw [s]
  funext j
  have t : delay (scale k f) j = k * delay f j := by
    cases j
    · exact (Nat.mul_zero _).symm
    · rfl
  simp only [scale,adj,t,Nat.mul_add]

theorem fifth (p : 0 < n) (h : Four n) :
    q (n4 n) = scale 7 (adj (x n)) := by
  have a := at_four p h
  exact run_shift (k:=7) (later (later (later p))) (by decide) (by decide)
    a.1 (front_one p h.1 a.1) a.2

theorem spacing (p : 0 < n) (h : Four n) : Clean (n4 n) ↔ Bits (adj (x n)) := by
  have r : 0 < n4 n := pos_step p 4
  have a := fifth p h
  constructor
  · intro u j
    have b := flat r u.1 u.2
    have m : x (next (n4 n)) j < 10 := small ..
    rw [b,a] at m
    unfold scale at m
    omega
  · intro u
    exact (pure r a (fun j => by unfold scale; have := u j; omega)).1

theorem seventh (p : 0 < n) (h : Four n) (u : Clean (n4 n)) :
    q (n6 n) = scale 5 (adj (adj (x n))) := by
  have a := (spacing p h).mp u
  have b := flat (n:=n4 n) (pos_step p 4) u.1 u.2
  have g := double u.1
  rw [b,fifth p h] at g
  have r : q (n5 n) = scale 14 (adj (x n)) := by
    rw [show q (n5 n) = _ from g]
    funext j; unfold scale; omega
  have t : adj (x n) 0 = 1 := front_one p h.1 (at_four p h).1
  exact run_shift (n:=n5 n) (k:=5) (pos_step p 5) (by decide) (by decide) a t r

#print axioms FourPhase.Early.at_four
#print axioms FourPhase.Early.four_of_bits
#print axioms FourPhase.Early.run_shift
#print axioms FourPhase.Early.spacing
#print axioms FourPhase.Early.seventh
end FourPhase.Early
