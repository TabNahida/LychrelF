import ShiftClock

/-! Attaining the longest delay between successive increases in width. -/
namespace Slow
open Shift Middle PowerRoots
set_option maxHeartbeats 2000000
variable {b x y r t i j k : Nat} {hb : 1<b}

theorem sum (b x t i : Nat) : atTime b x (t+i) = atTime b (atTime b x t) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change next b (atTime b x (t+i)) = next b (atTime b (atTime b x t) i)
    rw [ih]

theorem pos (h : 0<x) (t : Nat) : 0<atTime b x t :=
  Nat.lt_of_lt_of_le h (monotone x 0 (Nat.zero_le t))

theorem mono (hb : 1<b) (x : Nat) (e : i≤j) :
    width hb (atTime b x i) ≤ width hb (atTime b x j) := by
  unfold width
  rw [← Ordinary.width_eq,← Ordinary.width_eq]
  exact PowerBases.width_mono hb (monotone x i e)

def Held (hb : 1<b) (x t : Nat) := width hb (atTime b x t)=width hb x

theorem Held.prefix (h : Held hb x t) (l : i≤t) : Held hb x i := by
  exact Nat.le_antisymm (Nat.le_trans (mono hb x l) (Nat.le_of_eq h)) (mono hb x (Nat.zero_le i))

theorem Held.plain (h : Held hb x t) (p : 0<x) (l : i<t) :
    upper hb (atTime b x i) 0=0 := by
  have a : width hb (atTime b x (i+1)) =
      width hb (atTime b x i)+upper hb (atTime b x i) 0 := (grows hb _ (pos p i)).1
  rw [show width hb (atTime b x (i+1)) = width hb x from h.prefix l,
      show width hb (atTime b x i) = width hb x from h.prefix (Nat.le_of_lt l)] at a
  omega

theorem Held.pre (h : Held hb x t) (p : 0<x) (ok : j<width hb x) :
    Pre b (2^t) (high hb x j + low hb x j) (pair hb (atTime b x t) j)
      (code (up hb x j) t) (code (down hb x j) t)
      (code (up hb x (j+1)) t) (code (down hb x (j+1)) t) := by
  induction t with
  | zero =>
    rw [Nat.add_comm]
    exact .beginAt _
  | succ t ih =>
    have c := col hb (n:=atTime b x t) (j:=j) (Nat.lt_of_lt_of_le ok (mono hb x (Nat.zero_le t)))
    conv at c => arg 7; rw [h.plain p (by omega),Nat.add_zero]
    rw [Nat.pow_succ,Nat.mul_comm]
    conv => arg 4; unfold pair; rw [Nat.add_comm]
    exact (ih (h.prefix (by omega))).more c

theorem Held.first (h : Held hb x t) (p : 0<x) :
    code (down hb x 1) t=0 ∧
    pair hb (atTime b x t) 0 = 2^t*(high hb x 0+low hb x 0)+code (up hb x 1) t := by
  have c := h.pre p (nonempty hb p)
  have a : code (up hb x 0) t = 0 := codeZero (fun i e => h.plain p e)
  have f : code (down hb x 0) t = 0 := codeZero (fun _ _ => rfl)
  have z := (c.stuck a).1 f
  refine ⟨z,?_⟩
  simpa only [a,z,f,Nat.mul_zero,Nat.add_zero] using c.total

theorem grow (hb : 1<b) (e : b≤2^r) (p : 0<x) :
    width hb x+1 ≤ width hb (atTime b x (r+1)) := by
  apply Classical.byContradiction; intro bad
  have h : Held hb x (r+1) :=
    Nat.le_antisymm (by omega) (mono hb x (Nat.zero_le (r+1)))
  have z := (h.prefix (Nat.le_succ r)).first p
  have c := col hb (n:=atTime b x r) (nonempty hb (pos p r))
  have m : b≤2^r*(high hb x 0+low hb x 0) :=
    Nat.le_trans e (Nat.le_mul_of_pos_right _ (by have := leading hb p;omega))
  have a := h.plain p (Nat.lt_succ_self r)
  unfold Col at c
  omega

theorem growth (hb : 1<b) (e : b≤2^r) (p : 0<x) (k : Nat) :
    width hb x+k ≤ width hb (atTime b x (k*(r+1))) := by
  induction k with
  | zero => simp [atTime,Ordinary.orbit]
  | succ k ih =>
    rw [Nat.succ_mul,sum]
    exact Nat.le_trans (Nat.succ_le_succ ih) (grow hb e (pos p _))

theorem Held.outer (h : Held hb x r) (pow : 2^r=b) (p : 0<x)
    (last : low hb (atTime b x (r+1)) 0=0) :
    high hb x 0=1 ∧ low hb x 0=0 ∧ code (up hb x 1) r=0 := by
  obtain ⟨_,u⟩ := h.first p
  have a := leading hb p
  have c := col hb (n:=atTime b x r) (nonempty hb (pos p r))
  have f : lower hb (atTime b x r) 0=0 := rfl
  have m := Nat.le_mul_of_pos_right b (show 0<high hb x 0+low hb x 0 by omega)
  change low hb (next b (atTime b x r)) 0=0 at last
  rw [pow] at u
  have hi : high hb x 0+low hb x 0 ≤ 1 := by
    apply Classical.byContradiction; intro bad
    have t := Nat.mul_le_mul_left b (show 2≤high hb x 0+low hb x 0 by omega)
    rw [Nat.mul_two] at t
    unfold Col at c; omega
  rw [show high hb x 0+low hb x 0=1 by omega,Nat.mul_one] at u
  unfold Col at c
  omega

theorem split (hb : 1<b) (pow : 2^r=b) (p : 0<x)
    (w : width hb (atTime b x ((k+1)*(r+1))) = width hb x+(k+1))
    (last : low hb (atTime b x ((k+1)*(r+1))) 0=0) :
    let y := atTime b x (k*(r+1))
    width hb y=width hb x+k ∧ Held hb y r ∧ high hb y 0=1 ∧ low hb y 0=0 := by
  let z := atTime b x (k*(r+1))
  have a : width hb x+k≤width hb z := growth hb (Nat.le_of_eq pow.symm) p k
  have c : width hb z≤width hb (atTime b z r) := mono hb z (Nat.zero_le r)
  rw [Nat.succ_mul,sum] at w last
  change width hb (next b (atTime b z r))=_ at w
  change low hb (next b (atTime b z r)) 0=0 at last
  have zp : 0<z := pos p _
  have e := (grows hb _ (pos (b:=b) zp r)).1
  rw [finalCarry hb (pos (b:=b) zp r) last] at e
  have h : Held hb z r := by unfold Held;omega
  have q := h.outer pow zp last
  exact ⟨by change width hb z=_;omega,h,q.1,q.2.1⟩

#print axioms split
end Slow
