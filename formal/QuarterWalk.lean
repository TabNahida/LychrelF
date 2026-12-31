import QuarterPeriod

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

abbrev Seq := List Nat

def word (x : Nat) : Nat → Seq
  | 0 => []
  | n+1 => A x :: word (T x) n

def symbol (w : Seq) (i : Nat) := (w[i]?).getD 0

theorem readWord (h : i<p) : symbol (word x p) i=A (O x i) := by
  induction p generalizing x i with
  | zero => omega
  | succ p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [word,←along]
      exact ih (x:=T x) (by omega)

theorem recur (r : Repeats A x 0 p) (hp : 0<p) (i : Nat) :
    A (O x i)=symbol (word x p) (i%p) := by
  rw [readWord (Nat.mod_lt i hp)]
  have aux (m n : Nat) : A (O x m)=A (O x (m+n*p)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact ih.trans (r _ (by omega))
  have a := aux (i%p) (i/p)
  rw [Nat.mul_comm (i/p),Nat.mod_add_div] at a
  exact a.symm

/-- Try both possible carries at the next unknown pair. The prescribed
leading sums repeat, whereas the other sums need not do so. -/
def stopTwo (w : Seq) (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | n+1,i,a,b =>
    each 2 fun h =>
      let r := one a (up b h)
      r != symbol w ((i+1)%p) || stopTwo w p n (i+1) r (two a b h)

def stopThree (w : Seq) (p : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | n+1,i,a,b,c =>
    each 2 fun h =>
      let u := up c h
      let r := one a (up b u)
      r != symbol w ((i+1)%p) || stopThree w p n (i+1) r (two a b u) (three a b c h)

theorem keepsTwo (hx : 0<x) (r : Repeats A x 0 p) (hp : 0<p) (n i : Nat) :
    stopTwo (word x p) p n i (A (O x i)) (B (O x i))=false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases h : stopTwo (word x p) p (n+1) i (A (O x i)) (B (O x i))=true
    · rw [stopTwo] at h
      have hy := at_pos hx i
      have v := extract h (hiBound (O x i) 2)
      dsimp only at v
      rw [show up (B (O x i)) (upper ten (O x i) 2)=upper ten (O x i) 1 from (highEq _ 1 hy).1.symm,←stepA hy,←stepB hy] at v
      change ((A (O x (i+1)) != symbol (word x p) ((i+1)%p)) ||
        stopTwo (word x p) p n (i+1) (A (O x (i+1))) (B (O x (i+1))))=true at v
      rw [ih,←recur r hp] at v
      simp at v
    · exact Bool.eq_false_iff.mpr h

theorem keepsThree (hx : 0<x) (r : Repeats A x 0 p) (hp : 0<p) (n i : Nat) :
    stopThree (word x p) p n i (A (O x i)) (B (O x i)) (C (O x i))=false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases h : stopThree (word x p) p (n+1) i (A (O x i)) (B (O x i)) (C (O x i))=true
    · rw [stopThree] at h
      have hy := at_pos hx i
      have v := extract h (hiBound (O x i) 3)
      dsimp only at v
      rw [show up (C (O x i)) (upper ten (O x i) 3)=upper ten (O x i) 2 from (highEq _ 2 hy).1.symm,show up (B (O x i)) (upper ten (O x i) 2)=upper ten (O x i) 1 from (highEq _ 1 hy).1.symm,←stepA hy,←stepB hy,←stepC hy] at v
      change ((A (O x (i+1)) != symbol (word x p) ((i+1)%p)) ||
        stopThree (word x p) p n (i+1) (A (O x (i+1))) (B (O x (i+1)))
          (C (O x (i+1))))=true at v
      rw [ih,←recur r hp] at v
      simp at v
    · exact Bool.eq_false_iff.mpr h

def filterSteps (p : Nat) := max 9 (p+5)

def reject (p a : Nat) (w : Seq) :=
  each 19 fun b =>
    stopTwo w p (filterSteps p) 0 a b ||
    ((p==3 || p==6) && each 19 fun c => stopThree w p 9 0 a b c)

theorem realCycle (hx : 0<x) (r : Repeats A x 0 p) (hp : 0<p) :
    reject p (A x) (word x p) ≠ true := by
  intro f
  have h := extract f (qBound x 1)
  have d := keepsTwo hx r hp (filterSteps p) 0
  change stopTwo (word x p) p (filterSteps p) 0 (A x) (B x)=false at d
  change (stopTwo (word x p) p (filterSteps p) 0 (A x) (B x) ||
    ((p==3 || p==6) && each 19 fun c => stopThree (word x p) p 9 0 (A x) (B x) c))=true at h
  rw [d,Bool.false_or,Bool.and_eq_true] at h
  have e := extract h.2 (qBound x 2)
  have g := keepsThree hx r hp 9 0
  exact Bool.false_ne_true (g.symm.trans e)

end DecimalRead.Quarter
