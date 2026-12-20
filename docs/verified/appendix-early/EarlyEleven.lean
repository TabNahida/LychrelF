import EarlyBand

/-!
The tenth and eleventh fastest visit records pick out the same
inputs. Read the initial palindrome for inclusive counts and the
first output for the positive-time version.
-/
namespace FourPhase.Early
open Orbit Prefix
set_option maxRecDepth 20000

def Tenth (n : Nat) := Ninth n ∧ NoFive (x n)
variable {n : Nat}

theorem before_ten (p : 0 < n) (h : Ninth n) :
    q (n6 (n8 n)) = adj (band (x n)) := by
  have d := form p h
  have t := fifth (n:=n8 n) (pos_step p 8) d.1.2.2
  rw [d.2] at t
  exact fifteen (n:=n4 (n8 n)) (pos_step p 12) h.2
    (front_one p h.1 (simple_wide h.2).1) t

theorem again (p : 0 < n) (pal : hit n = 1) (first : x n 0 = 6)
    (digits : ∀ j, x n j ≤ 2 ∨ x n j = 6) : hit (n2 n) = 1 := by
  let d : Seq := fun j => x n j / 5
  let w : Seq := fun j => 2*x n j - 9*d j
  have xq := double pal
  have a := fixed (n:=n) (d:=d) (fun j => by unfold d; have := digits j; omega)
    (fun j => by rw [xq]; unfold d scale; have := digits j; omega)
  have g : d 0 = 1 := by unfold d; rw [first]
  have u := a.shift (w:=w) p g (fun j => by
    have := digits j
    rw [xq]; unfold scale w d; omega)
  have b (j : Nat) : w j ≤ 4 := by unfold w d; have := digits j; omega
  exact (no_carry (later p) (by
    intro j
    have z : delay w j ≤ 4 := by cases j; exact Nat.zero_le _; exact b _
    rw [u,adj]
    have := b j
    omega)).1

theorem ten_then_eleven (p : 0 < n) (h : Tenth n) :
    Clean (n6 (n8 n)) ∧ hit (next (n8 (n8 n))) = 1 := by
  have r := before_ten p h.1
  have a := h.1.2
  have b := front_one p h.1.1 (simple_wide a).1
  have z := pure (n:=n6 (n8 n)) (pos_step p 14) r ((free a b).mpr h.2)
  refine ⟨z.1,again (n:=n7 (n8 n)) (pos_step p 15) z.1.1 ?_ ?_⟩
  · change x (next (n6 (n8 n))) 0 = 6
    rw [z.2]; exact first_band a b
  · change ∀ j, x (next (n6 (n8 n))) j ≤ 2 ∨ x (next (n6 (n8 n))) j = 6
    rw [z.2]; exact digits_band a b h.2

theorem require_ten {t : Nat} (p : 0 < n) (l : 15 ≤ t) (g : hit n = 1)
    (a : Follows n 1 t) : Tenth n := by
  have r := read_words p (schedule (by omega) g a)
  have z : Clean (n6 (n8 n)) := a 14 (by omega)
  have c := flat (n:=n6 (n8 n)) (pos_step p 14) z.1 z.2
  rw [before_ten p r] at c
  refine ⟨r,(free r.2 (front_one p g (simple_wide r.2).1)).mp ?_⟩
  rw [← c]
  exact fun _ => small ..

theorem arrive (p : 0 < n) (h : Tenth n) :
    10 ≤ visits n 15 ∧ 11 ≤ visits n 17 := by
  have u := enough (form p h.1).1
  have a := ten_then_eleven p h
  have b := yes (up (up (up u))) a.1.1
  exact ⟨b,yes (up b) a.2⟩

theorem first_both (p : 0 < n) :
    (10 ≤ visits n 15 ↔ Tenth n) ∧ (11 ≤ visits n 17 ↔ Tenth n) := by
  constructor
  · constructor
    · intro h
      have z := inclusive p (show Day 0 15 10 by unfold Day; decide) h
      exact require_ten p (Nat.le_refl 15) z.1 z.2.2
    · exact fun h => (arrive p h).1
  · constructor
    · intro h
      have z := inclusive p (show Day 0 17 11 by unfold Day; decide) h
      exact require_ten p (by decide : 15 ≤ 17) z.1 z.2.2
    · exact fun h => (arrive p h).2

theorem first_positive (p : 0 < n) :
    (10 ≤ hits n 16 ↔ Tenth (next n)) ∧ (11 ≤ hits n 18 ↔ Tenth (next n)) := by
  rw [← passed (n:=n) 15,← passed (n:=n) 17]
  exact first_both (later p)

theorem lockstep (p : 0 < n) :
    (hits n 16 = 10 ↔ hits n 18 = 11) ∧
    (visits n 15 = 10 ↔ visits n 17 = 11) := by
  have r (m : Nat) (b : 0 < m) : visits m 15 = 10 ↔ visits m 17 = 11 := by
    obtain ⟨x,y⟩ := first_both b
    constructor
    · intro h
      have a := y.mpr (x.mp (Nat.le_of_eq h.symm))
      exact (inclusive b (show Day 0 17 11 by unfold Day; decide) a).2.1
    · intro h
      have a := x.mpr (y.mp (Nat.le_of_eq h.symm))
      exact (inclusive b (show Day 0 15 10 by unfold Day; decide) a).2.1
  exact ⟨by rw [← passed (n:=n) 15,← passed (n:=n) 17]; exact r _ (later p),r _ p⟩

#print axioms FourPhase.Early.again
#print axioms FourPhase.Early.ten_then_eleven
#print axioms FourPhase.Early.first_both
#print axioms FourPhase.Early.first_positive
#print axioms FourPhase.Early.lockstep
end FourPhase.Early
