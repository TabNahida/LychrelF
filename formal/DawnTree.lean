import DawnGate

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def key (x i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pair ten x i + 32 * key x (i+1) n

def allPrev : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, f => f 0
  | k+1,y,g,f =>
    let z := moves g (y%32)
    let ok := fun n =>
      n == 0 || allPrev k (y/32) (n%32) (fun a => f (n/32-1 + 32*a))
    ok (z%1024) && ok (z/1024)

theorem real_all (hx : 0<x) (k i : Nat) {f : Nat → Bool}
    (pass : allPrev k (key (T x) i k) (gate x i) f=true) :
    f (key x i k)=true := by
  induction k generalizing i f with
  | zero => exact pass
  | succ k ih =>
    have a : pair ten (T x) i < 32 := Nat.lt_trans (qBound _ _) (by decide)
    have b : gate x (i+1) < 32 := Nat.lt_trans (label hx _).2 (by decide)
    have u : entry (pair ten x i) (gate x (i+1)) ≠ 0 := by unfold entry; omega
    have hi (y : Nat) : (pair ten (T x) i+32*y)/32=y := by omega
    have lo (y : Nat) : (pair ten (T x) i+32*y)%32=pair ten (T x) i := by omega
    rw [allPrev,key] at pass
    simp only [lo,hi,Bool.and_eq_true] at pass
    let e := entry (pair ten x i) (gate x (i+1))
    have v : allPrev k (key (T x) (i+1) k) (e%32)
        (fun t => f (e/32-1+32*t))=true := by
      rcases real hx i with r|r
      · have p := pass.1
        rw [r] at p
        simpa only [beq_iff_eq,u,decide_false,Bool.or_eq_true,false_or] using p
      · have p := pass.2
        rw [r] at p
        simpa only [beq_iff_eq,u,decide_false,Bool.or_eq_true,false_or] using p
    rw [show e%32=gate x (i+1) by unfold e entry; omega,
        show e/32-1=pair ten x i by unfold e entry; omega] at v
    rw [key]
    exact ih _ v

def mask : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,w => 11*(w%2)+32*mask n (w/2)

end DecimalRead.Back
