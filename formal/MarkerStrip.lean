import MarkerBinary

/-!
Track both ends of the binary strip. A simultaneous loss of two
columns on each side cannot recur without a compensating step.
-/
namespace Marker.Binary
open Middle (width next)
open Ordinary (orbit rev)
variable {n a z i : Nat}

def left (n a : Nat) := a+trim (Q n a)
def right (n z : Nat) := z-trim (Q n z)
def debt (n a z : Nat) := if Q n a = 1 ∧ Q n z = 1 then 1 else 0

theorem triple_step (s : Strip n a z) (l : left n a ≤ i) (r : i+2 ≤ right n z) :
    perm (Q (next 2 n) i) (Q (next 2 n) (i+1)) (Q (next 2 n) (i+2)) := by
  unfold left at l
  unfold right at r
  have := limits (Q n a)
  have := limits (Q n z)
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  subst i
  have v := (rules (s.triple j (by omega) (by omega))
    (show G n ≤ 1 from Middle.bit_bound hb _ _)).1
  have u (x : Nat) (lo : j ≤ x) (hi : x ≤ j+2) :=
    update s (i:=x) (by omega) (by omega)
  have f : Q (next 2 n) (j+2) = out (Q n (j+1)) (Q n (j+2)) (Q n (j+3)) (G n) := u (j+1) (by omega) (by omega)
  have g : Q (next 2 n) (j+3) = out (Q n (j+2)) (Q n (j+3)) (Q n (j+4)) (G n) := u (j+2) (by omega) (by omega)
  have q : Q n (j+4) = Q n (j+1) := Strip.again s (i:=j+1) (by omega) (by omega)
  change perm (Q (next 2 n) (j+1)) (Q (next 2 n) (j+2)) (Q (next 2 n) (j+3))
  rwa [u j (by omega) (by omega),f,g,Strip.again s (i:=j) (by omega) (by omega),q]

theorem inside (s : Strip n a z) : Strip (next 2 n) (left n a) (right n z) := by
  refine ⟨?_,fun i => triple_step s⟩
  have := s.fit
  have := Middle.length_step hb n
  unfold right
  omega

theorem edge_left (s : Strip n a z) (room : a+5 ≤ z)
    (bad : Q n a = 1) (quiet : G n = 0) :
    Q (next 2 n) (left n a) ≠ 1 := by
  have u := limits (Q n a)
  have := limits (Q n z)
  have v := (rules (s.triple a (by omega) (by omega))
    (show G n ≤ 1 from Middle.bit_bound hb _ _)).2.1 bad quiet
  have e : Q (next 2 n) (a+2) = out (Q n (a+1)) (Q n (a+2)) (Q n (a+3)) (G n) :=
    update s (i:=a+1) (by omega) (by omega)
  rwa [left,u.2.2.mp bad,e,Strip.again s (by omega) (by omega)]

theorem edge_right (s : Strip n a z) (room : a+5 ≤ z)
    (bad : Q n z = 1 ∨ G n = 1) : Q (next 2 n) (right n z) ≠ 1 := by
  have := limits (Q n a)
  have w := limits (Q n z)
  obtain ⟨j,e⟩ : ∃ j, z = j+3 := ⟨z-3,by omega⟩
  subst z
  have p : perm (Q n (j+1)) (Q n (j+2)) (Q n (j+3)) :=
    s.triple (j+1) (by omega) (by omega)
  have v := (rules p (show G n ≤ 1 from Middle.bit_bound hb _ _)).2.2
  by_cases one : Q n (j+3) = 1
  · have h := update s (i:=j) (by omega) (by omega)
    have r := v.1 one
    have f := Strip.again s (i:=j) (by omega) (by omega)
    rw [f] at r
    rwa [right,show j+3-trim (Q n (j+3)) = j+1 by omega,h]
  have h : Q (next 2 n) (j+2) = out (Q n (j+1)) (Q n (j+2)) (Q n (j+3)) (G n) :=
    update s (i:=j+1) (by omega) (by omega)
  rw [right,show j+3-trim (Q n (j+3)) = j+2 by omega,h]
  exact v.2 one (bad.resolve_left one)

theorem charge (s : Strip n a z) (room : a+5 ≤ z) :
    trim (Q n a)+trim (Q n z)+debt (next 2 n) (left n a) (right n z) ≤ 3+debt n a z := by
  have := edge_left s room
  have := edge_right s room
  have : G n ≤ 1 := Middle.bit_bound hb _ _
  unfold debt trim
  repeat' first | omega | split

theorem avoid {t : Nat} (s : Strip n a z) (length : a+3*t+2+debt n a z ≤ z) :
    orbit 2 n t ≠ rev 2 (orbit 2 n t) := by
  induction t generalizing a z n with
  | zero => exact s.not_pal (by omega)
  | succ t ih =>
    have room : a+5 ≤ z := by omega
    have := charge s room
    have := limits (Q n z)
    rw [show t+1 = 1+t by omega,Middle.shift]
    apply ih (inside s)
    unfold left right at *
    omega

theorem through {t : Nat} (s : Strip n a z) (length : a+3*t+2+debt n a z ≤ z)
    (j : Nat) (time : j ≤ t) : orbit 2 n j ≠ rev 2 (orbit 2 n j) :=
  avoid s (by omega)

#print axioms Marker.Binary.charge
#print axioms Marker.Binary.through
end Marker.Binary
