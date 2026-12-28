import DecimalAlternationChecks
import DecimalPhaseLoop

/-! The last nine growth bits suffice for a bound on all earlier hits. -/
namespace DecimalAlternation
open DecimalPhase
open Guard.Budget (ten hiBound qBound)
open Middle (next upper)
open Ordinary (orbit rev)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def record (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*record x n + hit (orbit 10 x (n+1))

def last (x p : Nat) := upper ten (orbit 10 x (p-1)) 0

theorem bit {i : Nat} (lt : i < 2) : rise i = i ∧ turn i < 2 := by
  rcases show i = 0 ∨ i = 1 by omega with h|h <;> subst i <;> decide

theorem move {n i x d m : Nat} (pos : 0 < x)
    (g : upper ten x 0 = i) (u : valid d x)
    (ok : probe (n+1) i (A x) (B x) d m = true) :
    let y := next 10 x
    let M := 2*m + hit y
    M ∈ records (9-n) i ∧
    ∃ e, valid e y ∧ probe n (turn i) (A y) (B y) e M = true := by
  have t : gain (B x) (upper ten x 2) = upper ten x 1 := carry x 1 pos
  have h : gain (A x) (upper ten x 1) = i := (carry x 0 pos).trans g
  rw [probe] at ok
  have yes := atLt ok (hiBound x 2)
  simp only [t,h,ite_true,outA pos,outB pos,Bool.and_eq_true] at yes
  dsimp only
  by_cases pal : next 10 x = rev 10 (next 10 x)
  · have a := onHit pos g u pal
    have k := yes.2
    rw [ite_eq_left a.1] at k
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    have e : hit (next 10 x) = 1 := ite_eq_left pal
    rw [e]
    exact ⟨k.1,_,a.2,k.2⟩
  have a := onMiss pos u pal
  have k := yes.1
  rw [ite_eq_right a.1] at k
  simp only [Bool.and_eq_true,decide_eq_true_eq] at k
  have e : hit (next 10 x) = 0 := ite_eq_right pal
  rw [e,Nat.add_zero]
  exact ⟨k.1,_,a.2,k.2⟩

theorem watched {i x p : Nat} (small : i < 2) (f : follows i x p)
    (t : Nat) (le : t ≤ p) (b : t ≤ 9) :
    (0 < t → record x t ∈ records t (last x t)) ∧
    ∃ d, valid d (orbit 10 x t) ∧
      probe (9-t) (advance i t) (A (orbit 10 x t)) (B (orbit 10 x t)) d (record x t) = true := by
  induction t with
  | zero =>
    have a : 0 < A x := Nat.add_pos_right _ (Middle.leading ten f.2.1)
    exact ⟨by omega,0,start x,initial small a (qBound x 0) (qBound x 1)⟩
  | succ t ih =>
    obtain ⟨d,u,r⟩ := (ih (by omega) (by omega)).2
    rw [show 9-t=9-(t+1)+1 by omega] at r
    have s := altPhase small t
    have g := (f.2.2 t le).trans (bit s).1
    have m := move (positive f.2.1 t) g u r
    rw [show 9-(9-(t+1)) = t+1 by omega] at m
    have e : last x (t+1) = advance i t := by
      rw [last,Nat.add_sub_cancel,g]
    rw [e]
    exact ⟨fun _ => m.1,m.2⟩

theorem shift (x t : Nat) : orbit 10 (next 10 x) t = orbit 10 x (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change next 10 (orbit 10 (next 10 x) t) = next 10 (orbit 10 x (t+1))
    rw [ih]

theorem stepPhase (i t : Nat) : advance (turn i) t = advance i (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg turn ih

theorem later {i x p : Nat} (small : i < 2) (f : follows i x (p+1)) :
    follows (turn i) (next 10 x) p := by
  have t := (bit small).2
  refine ⟨by omega,positive f.2.1 1,?_⟩
  intro k l
  rw [shift,stepPhase]
  exact f.2.2 _ (by omega)

theorem splitRecord (x p : Nat) :
    record x (p+1) = 2^p * hit (next 10 x) + record (next 10 x) p := by
  induction p with
  | zero => simp [record,orbit,next]
  | succ p ih =>
    rw [record,ih,record,shift,Nat.pow_succ,
      Nat.mul_comm (2^p) 2,Nat.mul_assoc]
    omega

theorem noFirst {i x p : Nat} (small : i < 2) (f : follows i x p) (long : 9 ≤ p) :
    next 10 x ≠ rev 10 (next 10 x) := by
  have bound : record x 9 < 256 := by
    have h := (watched small f 9 long (by decide)).1 (by decide)
    by_cases a : last x 9 = 0 <;> simp [records,a] at h <;> omega
  intro e
  have z : hit (next 10 x) = 1 := ite_eq_left e
  rw [splitRecord x 8,z] at bound
  omega

/-- Once the first nine steps alternate, the first output cannot be a
palindrome. Shift the window as long as the same condition holds. -/
theorem allLengths {i x p : Nat} (small : i < 2) (f : follows i x p) (pos : 0 < p) :
    record x p ∈ records (min p 9) (last x p) := by
  induction p generalizing i x with
  | zero => omega
  | succ p ih =>
    by_cases short : p+1 ≤ 9
    · rw [Nat.min_eq_left short]
      exact (watched small f (p+1) (by omega) short).1 pos
    have no : hit (next 10 x) = 0 := ite_eq_right (noFirst small f (by omega))
    have k := ih (bit small).2 (later small f) (by omega)
    have l : last (next 10 x) p = last x (p+1) := by
      rw [last,last,shift,show p-1+1=p+1-1 by omega]
    rw [l,show min p 9 = min (p+1) 9 by omega] at k
    rwa [splitRecord,no,Nat.mul_zero,Nat.zero_add]

theorem onlyTail {i x p t : Nat} (small : i < 2) (f : follows i x p) (long : 9 ≤ p)
    (left : 0 < t) (right : t+7 ≤ p) : orbit 10 x t ≠ rev 10 (orbit 10 x t) := by
  induction t generalizing x p i with
  | zero => omega
  | succ t ih =>
    by_cases early : t = 0
    · subst t
      exact noFirst small f long
    cases p with
    | zero => omega
    | succ p =>
      have sub := later small f
      by_cases b : 9 ≤ p
      · rw [←shift x t]
        exact ih (bit small).2 sub b (by omega) (by omega)
      have e : t = 1 := by omega
      subst t
      have bound : record x 9 < 128 := by
        have h := (watched small f 9 long (by decide)).1 (by decide)
        by_cases a : last x 9 = 0 <;> simp [records,a] at h <;> omega
      intro pal
      have z : hit (next 10 (next 10 x)) = 1 := ite_eq_left pal
      rw [splitRecord x 8,splitRecord (next 10 x) 7,z] at bound
      omega

end DecimalAlternation
