import ScaleParts

/-!
One symbolic transition certifies n successive quiet additions.
At extra step t use i=2^t−1, j=2^n−2^(t+1). The two slopes then
interpolate between the initial and terminal digit formulas.
-/
namespace ScaleDigits

def base (m : Nat) : Digit := ⟨m-1,m,m⟩
def wide (m : Nat) : Digit := ⟨2*m-1,2*m,m⟩

def atN (x : Tape) (n : Nat) := showAt x 0 (2^n-1)

def before (d : Digit) (u : Nat) : Digit := ⟨d.a+d.v,u+d.v,d.v⟩
def after (d : Digit) (u : Nat) : Digit := ⟨d.a+u,2*u,d.v⟩
def exitD (d : Digit) (u : Nat) : Digit := ⟨d.a,u,u⟩

def midway (x : Tape) (s : Row) (n t : Nat) : Row :=
  List.zipWith (fun d u => d.a+u*(2^t-1)+d.v*(2^n-2^t)) x s

def stretch (m : Nat) (p : Part) (x : Tape) (s : Row) : Option Tape :=
  if s.length = x.length ∧
      next (wide m) p .quiet (List.zipWith before x s) = some (List.zipWith after x s)
  then some (List.zipWith exitD x s) else none

variable {m n i j b t : Nat} {x y z : Tape} {p : Part} {s : Row}

theorem base_at (hm : 0<m) (n : Nat) :
    (base m).atUV 0 (2^n-1) = m*2^n-1 := by
  simp only [base,Digit.atUV,Nat.mul_zero,Nat.add_zero,Nat.mul_sub,Nat.mul_one]
  have := Nat.mul_le_mul_left m (Nat.one_le_pow n 2 (by decide))
  omega

theorem powers (lt : t<n) :
    1 ≤ (2:Nat)^t ∧ 2^(t+1) = 2^t+2^t ∧ 2^(t+1) ≤ (2:Nat)^n := by
  exact ⟨Nat.one_le_pow t 2 (by decide),by rw [Nat.pow_succ,Nat.mul_two],
    Nat.pow_le_pow_right (by decide) lt⟩

theorem wide_at (hm : 0<m) (lt : t<n) :
    (wide m).atUV (2^t-1) (2^n-2^(t+1)) = m*2^n-1 := by
  obtain ⟨lo,eq,hi⟩ := powers lt
  have a := Nat.mul_le_mul_left (2*m) lo
  have h := Nat.mul_le_mul_left m hi
  simp only [wide,Digit.atUV,Nat.mul_sub,Nat.mul_one,Nat.mul_assoc,eq,Nat.mul_add] at *
  omega

theorem begin_word (len : s.length = x.length) (n : Nat) :
    midway x s n 0 = atN x n := by
  induction x generalizing s with
  | nil => simp [midway,atN,showAt]
  | cons d x ih =>
    cases s with
    | nil => simp at len
    | cons u s =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have q := ih len
      simp [midway,atN,showAt,Digit.atUV] at q ⊢
      exact q

theorem end_word (x : Tape) (s : Row) (n : Nat) :
    midway x s n n = atN (List.zipWith exitD x s) n := by
  induction x generalizing s with
  | nil => simp [midway,atN,showAt]
  | cons d x ih =>
    cases s with
    | nil => simp [midway,atN,showAt]
    | cons u s =>
      have q := ih s
      simp [midway,atN,showAt,exitD,Digit.atUV] at q ⊢

theorem sweep (x : Tape) (s : Row) (lt : t<n) :
    showAt (List.zipWith before x s) (2^t-1) (2^n-2^(t+1)) = midway x s n t ∧
    showAt (List.zipWith after x s) (2^t-1) (2^n-2^(t+1)) = midway x s n (t+1) := by
  induction x generalizing s with
  | nil => simp [midway,showAt]
  | cons d x ih =>
    cases s with
    | nil => simp [midway,showAt]
    | cons u s =>
      obtain ⟨lo,eq,hi⟩ := powers lt
      have f := Nat.mul_le_mul_left u lo
      have g := Nat.mul_le_mul_left d.v lo
      have h := Nat.mul_le_mul_left d.v hi
      have q := ih s
      simp only [showAt,midway,List.zipWith_cons_cons,List.map_cons,List.cons.injEq] at q ⊢
      refine ⟨⟨?_,q.1⟩,⟨?_,q.2⟩⟩ <;>
        simp only [before,after,Digit.atUV,Nat.mul_sub,Nat.mul_one,Nat.add_mul,
          Nat.mul_assoc,eq,Nat.mul_add] at * <;> omega

theorem stretchOK (h : stretch m p x s = some y) (hm : 0<m) (n : Nat) :
    Line (m*2^n-1) p (atN x n) (List.replicate n .quiet) (atN y n) := by
  simp only [stretch] at h
  split at h
  · rename_i c
    cases h
    rw [←begin_word c.1,←end_word]
    suffices ∀ k, k ≤ n → Line (m*2^n-1) p (midway x s n 0)
        (List.replicate k .quiet) (midway x s n k) from this n (by omega)
    intro k hk
    induction k with
    | zero => exact .nil _
    | succ k ih =>
      have step := nextOK (wide_at hm (show k<n by omega)) c.2
      obtain ⟨a,b⟩ := sweep x s (show k<n by omega)
      rw [a,b] at step
      rw [List.replicate_succ']
      exact (ih (by omega)).join (.cons step (.nil _))
  · contradiction

end ScaleDigits
