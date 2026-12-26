import MarkerBand

/-!
A cyclic binary pattern that survives both choices of the growth bit.
Every triple in the protected interval is a permutation of 0,1,2.
In particular at least one pair has unequal digits.
-/
namespace Marker.Binary
open Middle (low high pair width lower upper next)
open Ordinary (orbit rev)
theorem hb : 1 < 2 := by decide
abbrev Q := pair hb
abbrev G (n : Nat) := upper hb n 0

def perm (x y z : Nat) := x+y+z = 3 ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z
instance (x y z : Nat) : Decidable (perm x y z) := by unfold perm; infer_instance

/-- Carry from the nearer sum x, consulting y only if x is one. -/
def bit (x y : Nat) := (x + y/2)/2

def out (x y z g : Nat) :=
  (y+bit x z)%2 + if g = 0 then (y+bit z x)%2 else (x+bit y z)%2

theorem table : ∀ x y z : Fin 3, ∀ g : Fin 2, perm x y z →
    perm (out x y z g) (out y z x g) (out z x y g) ∧
    (x.val = 1 → g.val = 0 → out y z x g ≠ 1) ∧
    (z.val = 1 → out z x y g ≠ 1) ∧
    (z.val ≠ 1 → g.val = 1 → out x y z g ≠ 1) := by
  decide +kernel

theorem rules {x y z g : Nat} (p : perm x y z) (h : g ≤ 1) :
    perm (out x y z g) (out y z x g) (out z x y g) ∧
    (x = 1 → g = 0 → out y z x g ≠ 1) ∧
    (z = 1 → out z x y g ≠ 1) ∧
    (z ≠ 1 → g = 1 → out x y z g ≠ 1) := by
  unfold perm at p
  exact table ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ⟨g,by omega⟩ p

structure Strip (n a z : Nat) : Prop where
  fit : z < width hb n
  triple : ∀ i, a ≤ i → i+2 ≤ z → perm (Q n i) (Q n (i+1)) (Q n (i+2))

variable {n a z i : Nat}

theorem Strip.again (s : Strip n a z) (l : a ≤ i) (r : i+3 ≤ z) :
    Q n (i+3) = Q n i := by
  have p := (s.triple i l (by omega)).1
  have q := (s.triple (i+1) (by omega) (by omega)).1
  change Q n (i+1) + Q n (i+2) + Q n (i+3) = 3 at q
  omega

theorem Strip.not_pal (s : Strip n a z) (room : a+2 ≤ z) : n ≠ rev 2 n := by
  intro hit
  have same (j : Nat) (h : j ≤ z) :
      Q n j = 2*low hb n j := by
    have := (Guard.pal_iff hb n).mp hit j (by have := s.fit; omega)
    unfold Q pair
    omega
  have w := (s.triple a (by omega) room).1
  rw [same _ (by omega),same _ (by omega),same _ room] at w
  omega

def trim (q : Nat) := if q = 1 then 2 else 1

theorem limits (q : Nat) : 1 ≤ trim q ∧ trim q ≤ 2 ∧ (q = 1 ↔ trim q = 2) := by
  unfold trim
  split <;> omega

theorem recover {x y u v w : Nat} (xx : x ≤ 2) (yy : y ≤ 2) (vu : v ≤ 1) (ww : w < 2)
    (column : x+v = 2*u+w) (near : x = 1 → v = y/2) : u = bit x y := by
  unfold bit
  by_cases h : x = 1
  · have := near h
    omega
  have : y/2 ≤ 1 := by omega
  rcases (show x = 0 ∨ x = 2 by omega) with a|a <;> subst x <;> omega

theorem left_bit (s : Strip n a z) (l : a+trim (Q n a) ≤ i+1) (r : i+2 ≤ z) :
    lower hb n (i+1) = bit (Q n i) (Q n (i+2)) := by
  have := limits (Q n a)
  have x : low hb (next 2 n) i < 2 := Middle.small hb _ _
  have p := Middle.low_column hb n i
  have : lower hb n i ≤ 1 := Middle.bit_bound hb _ _
  have := (s.triple i (by omega) r).1
  have z2 : Q n (i+2) ≤ 2 := peak hb n _
  apply recover (peak hb n i) z2 (Middle.bit_bound hb _ _) x p
  by_cases one : Q n i = 1
  · have d : a < i := by
      by_cases eq : i = a
      · subst i; omega
      omega
    have u := Strip.again s (i:=i-1) (by omega) (by omega)
    rw [show i-1+3 = i+2 by omega] at u
    have v := Middle.low_column hb n (i-1)
    rw [show i-1+1 = i by omega] at v
    have : low hb (next 2 n) (i-1) < 2 := Middle.small hb _ _
    have : lower hb n (i-1) ≤ 1 := Middle.bit_bound hb _ _
    have := (s.triple i (by omega) r).2.2.2
    intro _
    unfold Q at *
    change lower hb n i = pair hb n (i+2)/2
    omega
  exact fun h => False.elim (one h)

theorem right_bit (s : Strip n a z) (l : a ≤ i) (r : i+1+trim (Q n z) ≤ z) :
    upper hb n (i+2) = bit (Q n (i+2)) (Q n i) := by
  have := limits (Q n z)
  have f := s.fit
  have p := Middle.high_column hb n (i+2) (by omega)
  have : high hb (next 2 n) (i+2+G n) < 2 := Middle.small hb _ _
  have : upper hb n (i+2+1) ≤ 1 := Middle.bit_bound hb _ _
  have := (s.triple i l (by omega)).1
  have z2 : Q n i ≤ 2 := peak hb n _
  apply recover (peak hb n (i+2)) z2 (Middle.bit_bound hb _ _)
    (w:=high hb (next 2 n) (i+2+G n)) (Middle.small hb _ _) p
  by_cases one : Q n (i+2) = 1
  · have d : i+2 < z := by
      by_cases eq : i+2 = z
      · rw [eq] at one; omega
      omega
    have u := Strip.again s l (by omega)
    have v := Middle.high_column hb n (i+3) (by omega)
    have : high hb (next 2 n) (i+3+G n) < 2 := Middle.small hb _ _
    have : upper hb n (i+3+1) ≤ 1 := Middle.bit_bound hb _ _
    have := (s.triple i l (by omega)).2.2.2
    intro _
    change upper hb n (i+3) = Q n i / 2
    unfold Q G at *
    omega
  exact fun h => False.elim (one h)

theorem update (s : Strip n a z) (l : a+trim (Q n a) ≤ i+1)
    (r : i+1+trim (Q n z) ≤ z) :
    Q (next 2 n) (i+1) = out (Q n i) (Q n (i+1)) (Q n (i+2)) (G n) := by
  have := limits (Q n a)
  have := limits (Q n z)
  have f := s.fit
  have j := s.triple i (by omega) (by omega)
  have b := left_bit s l (by omega)
  have d := right_bit s (by omega) r
  have loweq : low hb (next 2 n) (i+1) = (Q n (i+1)+bit (Q n i) (Q n (i+2)))%2 := by
    have p := Middle.low_column hb n (i+1)
    have : low hb (next 2 n) (i+1) < 2 := Middle.small hb _ _
    unfold Q at *
    omega
  unfold out
  change low hb (next 2 n) (i+1) + _ = _
  rw [loweq]
  have u : high hb (next 2 n) (i+1) < 2 := Middle.small hb _ _
  have h := Middle.high_column hb n (i+1) (by omega)
  rw [show i+1+1 = i+2 by omega] at h
  have v : upper hb n (i+2+1) ≤ 1 := Middle.bit_bound hb _ _
  have : high hb (next 2 n) (i+1+G n) < 2 := Middle.small hb _ _
  rcases Middle.bit hb (n:=n) (j:=0) with g|g
  · simp only [G,g,Nat.add_zero,ite_true] at *
    unfold Q at *
    omega
  · have c := Middle.high_column hb n i (by omega)
    have qq := Middle.high_column hb n (i+2) (by omega)
    have : high hb (next 2 n) (i+2+G n) < 2 := Middle.small hb _ _
    simp only [G,g,show ¬(1:Nat) = 0 by decide,ite_false] at *
    have e : upper hb n (i+1) = bit (Q n (i+1)) (Q n (i+2)) := by
      apply recover (peak hb n _) (peak hb n _) (Middle.bit_bound hb _ _)
        (w:=high hb (next 2 n) (i+1+1)) (Middle.small hb _ _) h
      intro one
      have := j.2.2.1
      have := peak hb n (i+2)
      unfold Q at *
      change upper hb n (i+2) = pair hb n (i+2)/2
      omega
    unfold Q at *
    omega

end Marker.Binary
