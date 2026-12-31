import GaugeColumns

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- The n leading digits *after* applying T at least once, first digit in
the units position. -/
def trace : Nat → Nat → Nat
  | _,0 => 0
  | x,n+1 => H (T x) + 10*trace (T x) n

/-- Match a fixed leading-digit string. Use two or three sums. -/
def viable (deep : Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => true
  | n+1,a,b,c,w =>
    let go := fun d =>
      let h := if deep then up c d else d
      let i := up b h
      top a i == w%10 && viable deep n (one a i) (two a b h)
        (if deep then three a b c d else 0) (w/10)
    go 0 || go 1

theorem viable_true (deep : Bool) (hx : 0<x) (n : Nat) :
    viable deep n (A x) (B x) (if deep then C x else 0) (trace x n) = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have z := ih (pos hx)
    have u : trace x (n+1) % 10 = H (T x) := by
      rw [trace,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (smallH _)]
    have v : trace x (n+1) / 10 = trace (T x) n := by
      rw [trace,Nat.add_mul_div_left _ _ (by decide : 0<10),
        Nat.div_eq_of_lt (smallH _),Nat.zero_add]
    rw [viable,Bool.or_eq_true]
    rw [stepA hx,stepB hx,stepC hx,(highEq x 1 hx).1] at z
    rw [stepH hx,(highEq x 1 hx).1] at u
    cases deep
    · rcases Middle.bit ten (n:=x) (j:=2) with e|e
      · left
        simp only [e] at u z
        simpa [u,v,B,up] using z
      · right
        simp only [e] at u z
        simpa [u,v,B,up] using z
    · rw [(highEq x 2 hx).1] at u z
      rcases Middle.bit ten (n:=x) (j:=3) with e|e
      · left
        simp only [e] at u z
        simpa [u,v,B,C,up] using z
      · right
        simp only [e] at u z
        simpa [u,v,B,C,up] using z

def blocked (a w n : Nat) :=
  each 19 (fun b => !viable false n a b 0 w) ||
    (a == 2 && w == 115171842 && each 19 (fun b => each 19 (fun c =>
      !viable true n a b c w)))

theorem unblocked (hx : 0<x) (n : Nat) : blocked (A x) (trace x n) n = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [blocked,Bool.or_eq_true] at bad
  rcases bad with h|h
  · have z := extract h (qBound x 1)
    have v := viable_true false hx n
    simp only [Bool.false_eq_true,↓reduceIte] at v
    simp [v] at z
  · rw [Bool.and_eq_true] at h
    have z := extract (extract h.2 (qBound x 1)) (qBound x 2)
    have v := viable_true true hx n
    simp only [↓reduceIte] at v
    simp [v] at z

end DecimalRead
