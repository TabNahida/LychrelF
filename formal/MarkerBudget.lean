import MarkerBand

/-!
The invariant costs two units per ordinary addition and r units per
growth. All budget inequalities are strict to leave three pairs in
the band at the input to the final addition.
-/
namespace Marker
open Middle (width upper pair next)
open Ordinary (orbit rev)
variable {b : Nat} (hb : 1 < b) {n a z e r t : Nat}

def Budget (r n a z e t : Nat) :=
  r*a+r+2*e+2*t+(r-2)*width hb (orbit b n t) < r*z+(r-2)*width hb n

theorem Budget.room (s : Budget hb r n a z e t) : a+2 ≤ z := by
  have w : width hb n ≤ width hb (orbit b n t) := by
    clear s
    induction t with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans ih (Middle.length_step hb _).1
  have h := Nat.mul_le_mul_left (r-2) w
  unfold Budget at s
  have : r*(a+1) < r*z := by rw [Nat.mul_succ]; omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem Band.last (radix : 3 ≤ b) (rr : 2 ≤ r) (cap : 2^(r-1) < b)
    (d : Band hb n a z e) (small : e < r) (prev : b = 3 → n ≠ rev b n)
    (ok : Budget hb r n a z e t) :
    orbit b n (t+1) ≠ rev b (orbit b n (t+1)) := by
  induction t generalizing n a z e with
  | zero =>
    have room := Budget.room hb ok
    exact max_excludes hb radix (n:=n) (j:=a+1) (by have := d.fit; omega)
        (d.inside _ (by omega) (by omega)) prev
  | succ t ih =>
    have room := Budget.room hb ok
    have p := Middle.positive hb (n:=n) (by have := d.fit; omega)
    have np := max_excludes hb radix (n:=n) (j:=a+1) (by have := d.fit; omega)
        (d.inside _ (by omega) (by omega)) prev
    have bound := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ r-1 by omega)) cap
    rw [show t+1+1 = 1+(t+1) by omega,Middle.shift]
    change orbit b (next b n) (t+1) ≠ _
    have len := (Middle.grows hb n p).1
    unfold Budget at ok
    rw [show t+1 = 1+t by omega,Middle.shift] at ok
    change r*a+r+2*e+2*(1+t)+(r-2)*width hb (orbit b (next b n) t) < _ at ok
    rcases Middle.bit hb (n:=n) (j:=0) with q|q
    · have quiet := Band.quiet hb d bound (by omega) q
      rw [q,Nat.add_zero] at len
      by_cases f : e+1 < r
      · exact ih quiet f (fun _ => np) (by unfold Budget; rw [len]; omega)
      have tight := Band.restart hb quiet (by omega)
      apply ih tight (by omega) (fun _ => np)
      unfold Budget
      have last : r*z = r*(z-1)+r := by
        rw [←Nat.mul_succ,show (z-1).succ = z by omega]
      rw [len,Nat.mul_succ]
      omega
    · have rise := Band.rise hb d bound room q
      apply ih rise small (fun _ => np)
      unfold Budget
      rw [len,q,Nat.mul_succ,Nat.mul_succ]
      omega

#print axioms Marker.Band.last
end Marker
