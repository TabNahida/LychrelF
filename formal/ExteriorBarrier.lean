import ImagePairs
import SwitchLayer

/-!
Two consecutive offsets that cannot occur for a finite center. All
words may be padded. Stripping the forced outside digits from the two
words preserves the obstruction but shortens the input by two.
-/
namespace ExteriorBarrier
open Coded ImagePairs
variable {b : Nat}
set_option maxHeartbeats 1500000

private theorem wrap_value (a c : Fin b) (v : Word b) :
    value (wrap a v c) = c.val + b * (a.val*b^v.length + value v) := by
  change value (([a] ++ v) ++ [c]) = _
  rw [value_append, value_append, List.length_singleton, Nat.pow_one,
      show value [a] = a.val by simp [value,fromLow],
      show value [c] = c.val by simp [value,fromLow]]
  grind

private theorem strip (hb : 1 < b) {k t : Nat} (y : Word b)
    (len : y.length = k+2)
    (eq : value y = (b-1)*b^(k+1) + (t+1))
    (lt : mirrorSum y < b^(k+2)) :
    ∃ v : Word b, v.length = k ∧ t+1 = b * value v ∧ mirrorSum v < b^k := by
  obtain ⟨a,c,v,rfl,hv⟩ := peel len
  have small := EndpointGrowth.word_bound hb v
  rw [hv] at small
  have base : (b-1)*b^(k+1) = b*((b-1)*b^k) := by rw [Nat.pow_succ]; grind
  rw [wrap_value,hv,base] at eq
  rw [sum,layer,hv,show b^(k+2) = b*(b*b^k) by rw [Nat.pow_succ,Nat.pow_succ]; grind] at lt
  have top : a.val = b-1 := by
    apply Classical.byContradiction
    intro ne
    have h := Nat.mul_le_mul_right (b^k) (show a.val+1 ≤ b-1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have f := Nat.mul_le_mul_left b
      (show a.val*b^k+value v+1 ≤ (b-1)*b^k by omega)
    rw [Nat.mul_add b _ 1,Nat.mul_one] at f
    omega
  have low : c.val = 0 := by
    apply Classical.byContradiction
    intro ne
    have h := Nat.mul_le_mul_right (b^k) (show b ≤ a.val+c.val by omega)
    have := Nat.mul_le_mul_left b
      (show b*b^k ≤ (a.val+c.val)*b^k+mirrorSum v by omega)
    omega
  rw [low,Nat.add_zero,top] at lt
  rw [low,Nat.zero_add,top,Nat.mul_add] at eq
  refine ⟨v,hv,by omega,?_⟩
  apply Classical.byContradiction
  intro bad
  have h := Nat.add_mul (b-1) 1 (b^k)
  rw [show b-1+1 = b by omega,Nat.one_mul] at h
  have := Nat.mul_le_mul_left b (show b*b^k ≤ (b-1)*b^k+mirrorSum v by omega)
  omega

private theorem transfer (a c : Fin b) (x : Word b) {z : Nat}
    (eq : mirrorSum (wrap a x c)+1 = b*z) :
    z = (b-1)*b^x.length + (mirrorSum x+1) := by
  rw [sum,layer] at eq
  let t := (a.val+c.val)*b^x.length+mirrorSum x
  change a.val+c.val+b*t+1 = b*z at eq
  have l : t < z := by
    apply Classical.byContradiction
    intro no
    have := Nat.mul_le_mul_left b (show z ≤ t by omega)
    omega
  have r : z ≤ t+1 := by
    apply Classical.byContradiction
    intro no
    have h := Nat.mul_le_mul_left b (show t+2 ≤ z by omega)
    rw [Nat.mul_add,Nat.mul_two] at h
    omega
  have same : z = t+1 := by omega
  rw [same,Nat.mul_add b t 1,Nat.mul_one] at eq
  have s : a.val+c.val = b-1 := by omega
  rw [same]
  unfold t
  rw [s,Nat.add_assoc]

private theorem force (hb : 1 < b) (n : Nat) (x y : Word b)
    (lx : x.length = n) (ly : y.length = n+1)
    (eq : value y = (b-1)*b^n + (mirrorSum x+1)) :
    b^(n+1) ≤ mirrorSum y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    apply Classical.byContradiction
    intro bad
    cases n with
    | zero =>
      have h := EndpointGrowth.word_bound hb y
      rw [ly,Nat.pow_one] at h
      rw [Nat.pow_zero,Nat.mul_one] at eq
      omega
    | succ k =>
      obtain ⟨v,hv,r,lt⟩ := strip hb y ly eq (Nat.lt_of_not_ge bad)
      cases k with
      | zero =>
        have e : v = [] := List.length_eq_zero_iff.mp hv
        simp [e,value,fromLow] at r
      | succ m =>
        obtain ⟨a,c,u,rfl,hu⟩ := peel lx
        have seed := transfer a c u r
        rw [hu] at seed
        exact Nat.not_le_of_lt lt (ih m (by omega) u v hu hv seed)

theorem high (hb : 1 < b) (x y : Word b)
    (ly : y.length = x.length+1)
    (eq : value y = (b-1)*b^x.length + (mirrorSum x+1)) :
    b^y.length ≤ mirrorSum y := by
  rw [ly]
  exact force hb x.length x y rfl ly eq

theorem low (hb : 1 < b) (x y : Word b)
    (ly : y.length = x.length+1) (eq : value y+b^x.length = mirrorSum x) :
    mirrorSum y+1 < b^y.length := by
  have sx := SwitchLayer.bar_mirror x
  have sy := SwitchLayer.bar_mirror y
  have ty := SwitchLayer.bar_val y
  have e := Nat.add_mul (b-1) 1 (b^x.length)
  rw [show b-1+1 = b by omega,Nat.one_mul,Nat.mul_comm b,← Nat.pow_succ,show x.length.succ = y.length by omega] at e
  have h := high hb (SwitchLayer.bar x) (SwitchLayer.bar y)
    (by rw [SwitchLayer.bar_len,SwitchLayer.bar_len,ly])
    (by rw [SwitchLayer.bar_len]; omega)
  rw [SwitchLayer.bar_len] at h
  omega

#print axioms high
#print axioms low
end ExteriorBarrier
