import DecimalVisits

/-! Exact handling of one-, two- and three-digit inputs. This suffices
    for every transition from a positive starting value below 100. -/
namespace FourPhase.Orbit
open Coded Ordinary

structure Info where
  len : Nat
  tri : Triple
  rev : Nat

def info (n : Nat) : Info := ⟨size n,view n,Ordinary.rev 10 n⟩

def simple (n : Nat) : Info :=
  let x := n%10
  let y := n/10%10
  let z := n/100
  if n < 10 then ⟨1,⟨x+x,0,0⟩,x⟩
  else if n < 100 then ⟨2,⟨x+y,y+x,0⟩,10*x+y⟩
  else ⟨3,⟨x+z,2*y,z+x⟩,100*x+10*y+z⟩

theorem unroll {n : Nat} (a : 0 < n) : dec n = (⟨n%10,by omega⟩ : Fin 10) :: dec (n/10) := by
  unfold dec
  rw [digits,dite_eq_right (by omega)]

theorem one_digit {n : Nat} (a : 0 < n) (b : n < 10) :
    dec n = [⟨n, b⟩] := by
  rw [unroll a]
  have z : dec 0 = [] := by simp [dec,digits]
  simp only [Nat.mod_eq_of_lt b, Nat.div_eq_of_lt b,z]

theorem simple_exact {n : Nat} (a : 0 < n) (b : n < 1000) :
    info n = simple n := by
  unfold info size view Triple.read x y simple
  rw [Ordinary.reversal (by decide)]
  change Info.mk _ _ (value (dec n)) = _
  dsimp only
  split
  · rename_i h
    rw [one_digit a h]
    simp [atPos,value,fromLow,Nat.mod_eq_of_lt h]
  · split
    · rename_i h
      rw [unroll a, one_digit (n:=n/10) (by omega) (by omega)]
      simp [atPos,value,fromLow,Nat.mod_eq_of_lt (show n/10 < 10 by omega)]
      omega
    · rw [unroll a,unroll (n:=n/10) (by omega),
          one_digit (n:=n/10/10) (by omega) (by omega)]
      simp [atPos,value,fromLow]
      omega

theorem short_bound {n : Nat} (a : 0 < n) (b : n < 100) : 0 < next n ∧ next n < 1000 := by
  have v := congrArg Info.rev (simple_exact a (show n < 1000 by omega))
  simp only [info,simple] at v
  unfold next
  split at v <;> try split at v
  all_goals dsimp at v; omega

#print axioms FourPhase.Orbit.simple_exact
end FourPhase.Orbit
