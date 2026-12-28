import DecimalFront

/-!
Transfer of the exterior potential to genuine reverse-and-add orbits.
Measure a band by the number of positions omitted on the left and on the
right of the full list of pair sums. Reflection lets both ends share a rule.
-/
namespace DecimalTypical
open Middle (pair low high lower upper next width)
open Ordinary (orbit rev)
set_option maxHeartbeats 2500000

variable {x a b i : Nat} {v : Nat → Frame → Nat}

theorem reflect (h : i < width ten x) :
    pair ten x (width ten x-1-i) = pair ten x i := by
  have ht : high ten x i = low ten x (width ten x-1-i) := Middle.reflected _ h
  have ht' : high ten x (width ten x-1-i) =
      low ten x (width ten x-1-(width ten x-1-i)) :=
    Middle.reflected _ (show width ten x-1-i < width ten x by omega)
  rw [show width ten x-1-(width ten x-1-i) = i by omega] at ht'
  unfold pair
  omega

structure Zone (x a b : Nat) : Prop where
  room : 3 ≤ a
  right : 3 ≤ b
  start : (here x a).ok
  finish : (here x b).ok
  full : ∀ i, a ≤ i → i+b < width ten x → pair ten x i = 18

theorem Zone.flip (z : Zone x a b) : Zone x b a := by
  refine ⟨z.right,z.room,z.finish,z.start,?_⟩
  intro j l h
  have h' : j < width ten x := by omega
  rw [←reflect h']
  exact z.full _ (by omega) (by omega)

def amount (v : Nat → Frame → Nat) (x i : Nat) := v (pair ten x 0) (here x i)

theorem Zone.price (z : Zone x a b) (cert : Certificate v)
    (space : a+b+2 ≤ width ten x) :
    let y := next 10 x
    let r := a+advance x a
    (here y r).ok ∧
    122*advance x a + amount v x a ≤ 45 + 61*gain x + amount v y r := by
  have p : 0 < x := Middle.positive ten (by omega)
  have hs := cert.step (pair ten x 0) (here x a) (upper ten x 1) (lower ten x (a-3))
    (Middle.outer_pos ten p) (peek _ _) z.start
    (by have := Middle.bit ten (n:=x) (j:=1); omega)
    (by have := Middle.either ten (n:=x) (j:=a-3); omega)
  have h := (actual_frame z.room (by omega) (z.full a (by omega) (by omega))
    (z.full (a+1) (by omega) (by omega))).2
  have hg : gain x = (pair ten x 0+upper ten x 1)/10 :=
    (small_high (i:=0) (Middle.width_pos ten p)).2
  dsimp only at hs ⊢
  rw [←hg] at hs
  unfold amount
  rw [h,new_head p]
  exact hs

theorem Zone.low (z : Zone x a b) (space : a+b+2 ≤ width ten x)
    (le : a+advance x a ≤ i) (lt : i+b < width ten x) :
    Middle.low ten (next 10 x) i = 9 := by
  have e := z.full i (by omega) lt
  rw [(small_low x i).1,e]
  have c : lower ten x i = 1 := by
    by_cases l : i = a
    · subst i
      have h := (actual_frame z.room (by omega) e
        (z.full (a+1) (by omega) (by omega))).1
      have t := Middle.either ten (n:=x) (j:=a)
      unfold advance loss at le
      rw [←h] at le
      split at le
      · omega
      split at le <;> omega
    have m := (small_low x (i-1)).2
    rw [show i-1+1=i by omega,z.full (i-1) (by omega) (by omega)] at m
    have := Middle.either ten (n:=x) (j:=i-1)
    omega
  rw [c]

theorem Zone.step (z : Zone x a b) (cert : Certificate v)
    (space : a+b+2 ≤ width ten x) :
    Zone (next 10 x) (a+advance x a) (b+advance x b) := by
  refine ⟨by have := z.room; omega,by have := z.right; omega,
    (z.price cert space).1,(z.flip.price cert (by omega)).1,?_⟩
  intro j l h
  have p : 0 < x := Middle.positive ten (by omega)
  have w : width ten (next 10 x) = width ten x+gain x := (Middle.grows ten x p).1
  have ca := (advance_bounds x a).1
  have cb := (advance_bounds x b).1
  have e := z.low space l (by omega)
  have f := z.flip.low (by omega) (i:=width ten (next 10 x)-1-j)
    (by omega) (by omega)
  have k : high ten (next 10 x) j = Middle.low ten (next 10 x) (width ten (next 10 x)-1-j) :=
    Middle.reflected _ (show j < width ten (next 10 x) by omega)
  unfold pair
  omega

def Budget (v : Nat → Frame → Nat) (x a b t : Nat) :=
  122*(a+b+2)+90*t+298 ≤ 122*width ten x + amount v x a + amount v x b

theorem safe (cert : Certificate v) (z : Zone x a b) (p : 0 < x) (t : Nat)
    (budget : Budget v x a b t) : orbit 10 x (t+1) ≠ rev 10 (orbit 10 x (t+1)) := by
  induction t generalizing x a b with
  | zero =>
    have h := cert.span _ _ (Middle.outer_pos ten p) (peek _ _) z.start
    have k := cert.span _ _ (Middle.outer_pos ten p) (peek _ _) z.finish
    unfold Budget amount at budget
    exact Marker.max_excludes ten (by decide) (j:=a) (n:=x) (by omega)
      (z.full a (by omega) (by omega)) (by intro t; omega)
  | succ t ih =>
    have h := cert.span _ _ (Middle.outer_pos ten p) (peek _ _) z.start
    have k := cert.span _ _ (Middle.outer_pos ten p) (peek _ _) z.finish
    have space : a+b+2 ≤ width ten x := by
      unfold Budget amount at budget
      omega
    have le := (z.price cert space).2
    have ri := (z.flip.price cert (by omega)).2
    have len : width ten (next 10 x) = width ten x + gain x := (Middle.grows ten x p).1
    rw [show t+1+1=1+(t+1) by omega,Middle.shift]
    apply ih (z.step cert space) (by unfold next; omega)
    unfold Budget at *
    omega

theorem lifetime (cert : Certificate v) (z : Zone x a b)
    (t : Nat) (bound : 61*(a+b+2)+45*t+149 ≤ 61*width ten x) :
    orbit 10 x (t+1) ≠ rev 10 (orbit 10 x (t+1)) := by
  exact safe cert z (Middle.positive ten (by omega)) t (by unfold Budget; omega)

#print axioms DecimalTypical.Zone.step
#print axioms DecimalTypical.lifetime
end DecimalTypical
