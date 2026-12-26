import MaximumWord

/-!
Before the next maximal word, factor out the original repdigit. The
coefficient minus one is independent of D and has residue 1 modulo b-1
after every positive number of steps.
-/
namespace Maximum
open Coded
open Middle (width next)
open Ordinary (orbit)
variable {b : Nat} (hb : 1 < b)
include hb

theorem power_div (m : Nat) : b-1 ∣ b^m-1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := pow_pos hb m
    have e : b^(m+1)-1 = (b^m-1) + b^m*(b-1) := by
      rw [Nat.pow_succ,Nat.mul_sub,Nat.mul_one]
      have := Nat.mul_le_mul_left (b^m) (show 1 ≤ b by omega)
      rw [Nat.mul_one] at this
      omega
    rw [e]
    exact Nat.dvd_add ih (Nat.dvd_mul_left _ _)

theorem paired_sum (w : Word b) :
    b-1 ∣ value w + fromLow (w.map flip) := by
  induction w with
  | nil => simp [value,fromLow]
  | cons x w ih =>
    have a := pow_pos hb w.length
    have form : value (x::w) = x.val*b^w.length + value w := by
      simpa [show value [x] = x.val by simp [value,fromLow]] using value_append [x] w
    let v := fromLow (w.map flip)
    have eq : value (x::w) + fromLow ((x::w).map flip) =
        value w + v + x.val*(b^w.length-1) + (b-1)*(v+1) := by
      rw [form,List.map_cons,fromLow]
      have j := Nat.mul_add x.val (b^w.length-1) 1
      rw [show b^w.length-1+1 = b^w.length by omega,Nat.mul_one] at j
      have k := Nat.add_mul (b-1) 1 v
      rw [show b-1+1 = b by omega,Nat.one_mul] at k
      have d : x.val+(flip x).val = b-1 := by unfold flip; simp; omega
      rw [Nat.mul_add (b-1),Nat.mul_one]
      unfold v at *
      omega
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_add ih (Nat.dvd_trans (power_div hb _) (Nat.dvd_mul_left _ _)))
      (Nat.dvd_mul_right _ _)

theorem divides (u : Nat) : b-1 ∣ u+reflected hb u := by
  have a := paired_sum hb (prefixWord hb u)
  rw [(value_total hb u).1] at a
  exact a

def coefficient : Nat → Nat
  | 0 => 0
  | t+1 => advance hb (coefficient t)

theorem residue {t : Nat} (ht : 0 < t) : b-1 ∣ coefficient hb t - 1 := by
  cases t with
  | zero => omega
  | succ t =>
    rw [coefficient,advance,Nat.add_sub_cancel]
    exact divides hb _

theorem nonzero {t : Nat} (ht : 0 < t) : 0 < coefficient hb t := by
  cases t with
  | zero => omega
  | succ t => rw [coefficient,advance]; omega

theorem square (D : Nat) : multiple b D (b^D) = seed b (2*D) := by
  have p := pow_pos hb D
  have s := Nat.mul_add (b^D+1) (b^D-1) 1
  rw [show b^D-1+1 = b^D by omega,Nat.mul_one,Nat.add_mul,Nat.one_mul] at s
  unfold multiple seed
  rw [show 2*D = D+D by omega,Nat.pow_add]
  omega

theorem small {u D : Nat} (h : multiple b D u < seed b (2*D)) :
    width hb u ≤ D := by
  apply Middle.length_limit
  apply Classical.byContradiction
  intro large
  rw [←square hb] at h
  have e := Nat.mul_le_mul_right (seed b D) (show b^D+1 ≤ u+1 by omega)
  exact Nat.not_lt_of_ge e h

def term (b D t : Nat) := orbit b (seed b D) t

theorem below {D t : Nat} (hd : 0 < D) (endp : term b D t < seed b (2*D)) :
    term b D t = multiple b D (coefficient hb t) ∧ width hb (coefficient hb t) ≤ D := by
  induction t with
  | zero =>
    have eq : term b D 0 = multiple b D (coefficient hb 0) := by
      simp [term,orbit,coefficient,multiple]
    exact ⟨eq,small hb (eq ▸ endp)⟩
  | succ t ih =>
    have h : term b D t < term b D (t+1) := (Ordinary.increasing hb (positive hb hd) t).2
    obtain ⟨e,f⟩ := ih (by omega)
    have eq : term b D (t+1) = multiple b D (coefficient hb (t+1)) := by
      change next b (term b D t) = _
      rw [e,coefficient,addition hb hd f]
    exact ⟨eq,small hb (eq ▸ endp)⟩

theorem no_early {D t : Nat} (base : 4 ≤ b) (hd : 0 < D) (ht : 0 < t)
    (endp : term b D t < seed b (2*D)) :
    term b D t ≠ Ordinary.rev b (term b D t) := by
  obtain ⟨e,f⟩ := below hb hd endp
  rw [e,reversal hb hd f]
  intro h
  have z : coefficient hb t = reflected hb (coefficient hb t) := by
    unfold multiple at h
    have := Nat.eq_of_mul_eq_mul_right (positive hb hd) h
    omega
  have d := divides hb (coefficient hb t)
  rw [←z] at d
  have q := residue hb ht
  have w := Nat.dvd_sub d (Nat.dvd_add q q)
  have := nonzero hb ht
  rw [show coefficient hb t + coefficient hb t -
    (coefficient hb t-1+(coefficient hb t-1)) = 2 by omega] at w
  have := Nat.le_of_dvd (by decide : 0 < 2) w
  omega

#print axioms Maximum.below
#print axioms Maximum.no_early
end Maximum
