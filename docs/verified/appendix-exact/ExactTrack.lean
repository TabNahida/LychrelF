import ExactZero
import MidBasics

/-! When all 106 units are needed, every intervening credit is even.
A false match at any step would leave too few actual visits. Thus the
event at every step is the prescribed one, including every growth. -/
namespace FourPhase.Prefix.Exacts
open Orbit Middle
variable {n d : Nat} {f : Nat → Tree}

def sequence (s : Nat) : Nat → Plan
  | 0 => []
  | t+1 => signal s :: sequence (s+1) t

def Strict : Nat → Plan → Prop
  | _, [] => True
  | n, i::w => i/2 = δ n ∧ i%2 = hit (next n) ∧ Strict (next n) w

theorem realizes {w : Plan} (u : Strict n w) : Plays n w := by
  induction w generalizing n with
  | nil => trivial
  | cons i w ih => rw [Strict] at u; exact ⟨u.1,Nat.le_of_eq u.2.1,ih u.2.2⟩

theorem full (ok : Valid d f) {s t r : Nat} (p : 0 < n)
    (deadline : s+t=53) (bound : r ≤ 12)
    (low : cost (fee f d n) r ≤ 2*s) (high : r ≤ hits n t) :
    hits n t = r ∧ Strict n (sequence s t) := by
  induction t generalizing s r n with
  | zero =>
    rw [hits] at high
    exact ⟨Nat.le_antisymm high (Nat.zero_le _) |>.symm,trivial⟩
  | succ t ih =>
    have pos : 0 < r := by
      by_cases e : r=0
      · rw [e,cost] at low; omega
      · omega
    obtain ⟨b,x,h⟩ := (charge ok p).2
    have z := h r pos bound
    have w := z.1
    have v : b.toNat ≤ 1 := by cases b <;> decide
    have np : 0 < next n := by unfold next; omega
    rw [shift_hits] at high
    have y := clock ok np t (r-b.toNat) (by omega) (by omega)
    have checked := ih (s:=s+1) (r:=r-b.toNat) np (by omega) (by omega) (by omega) (by omega)
    have a := checked.1
    have e := z.2 (by omega) (by omega)
    rw [show cost (fee f d n) r / 2 = s by omega] at e
    rw [shift_hits,sequence,Strict,e]
    exact ⟨by omega,by omega,by omega,checked.2⟩

def route : Plan := [1,1,1,2,1,2,0,3,1,1,1,2,0,2,1,2,1,0,2,0,0,2,0,2,0,2,
   0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,0,2,0,2,0,2,1]

set_option maxRecDepth 16000
theorem route_ok :
    sequence 1 52 = route ∧ count route = 11 ∧ route.length = 52 ∧
      route.all (· < 4) = true := by decide +kernel

def Winner (n : Nat) := hit n = 1 ∧ Plays n route

theorem reaches (a : Winner n) : 12 ≤ hit n + hits n 52 := by
  have u := contributes a.2
  rw [route_ok.2.1,route_ok.2.2.1] at u
  rw [a.1]; omega

theorem force (ok : Valid d f) (p : 0 < n) (w : 12 ≤ hit n + hits n 52) :
    hit n = 1 ∧ hits n 52 = 11 ∧ Strict n route := by
  have init : cost initial 12 = 0 := by decide +kernel
  have h : hit n = 1 := by
    have b : hit n ≤ 1 := by unfold hit; split <;> decide
    by_cases a : hit n = 0
    · have z := lower ok p 52 12 (by decide) (by omega)
      omega
    · omega
  have x := virtual ok p h 11 (by decide)
  have a := full ok (s:=1) (r:=11) (t:=52) p (by decide) (by decide)
      (by simpa only [show 11+1=12 by decide,init] using x) (by omega)
  rw [route_ok.1] at a
  exact ⟨h,a⟩

theorem tight (ok : Valid d f) (p : 0 < n) :
    (hit n + hits n 52 = 12 ↔ Winner n) ∧ (hits n 53 = 12 ↔ Winner (next n)) := by
  have exact_block (m : Nat) (a : 0 < m) : hit m + hits m 52 = 12 ↔ Winner m := by
    constructor
    · intro h
      have u := force ok a (Nat.le_of_eq h.symm)
      exact ⟨u.1,realizes u.2.2⟩
    · intro h
      have u := force ok a (reaches h)
      rw [u.1,u.2.1]
  rw [show 53=52+1 by decide,shift_hits n 52]
  exact ⟨exact_block n p,exact_block (next n) (by unfold next; omega)⟩

#print axioms FourPhase.Prefix.Exacts.full
#print axioms FourPhase.Prefix.Exacts.route_ok
#print axioms FourPhase.Prefix.Exacts.force
#print axioms FourPhase.Prefix.Exacts.tight
end FourPhase.Prefix.Exacts
