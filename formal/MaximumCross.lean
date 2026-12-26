import MaximumSplit

/-!
The all-maximal word of twice the original length is the only possible
post-start palindrome up to that size in bases at least four. Reaching
it is equivalent to a palindrome in a D-digit auxiliary word.
-/
namespace Maximum
open Coded
open Middle (width next)
open Ordinary (orbit rev)

variable {b : Nat} (hb : 1 < b)

theorem formula (u : Nat) :
    advance hb u + rev b u = u + b^width hb u := by
  have := reverse_total hb u
  unfold advance
  omega

theorem first_two : coefficient hb 1 = 1 ∧ coefficient hb 2 = b := by
  have one : coefficient hb 1 = 1 := by
    simp [coefficient,advance,reflected,prefixWord,digits,fromLow]
  have len : width hb 1 = 1 := by
    unfold width
    rw [digits,dite_eq_right (by decide),Nat.div_eq_of_lt hb]
    simp [digits]
  have rev1 : rev b 1 = 1 := by
    rw [Ordinary.reversal hb,digits,dite_eq_right (by decide),Nat.div_eq_of_lt hb]
    simp [digits,value,fromLow,Nat.mod_eq_of_lt hb]
  have a := formula hb 1
  rw [len,Nat.pow_one,rev1] at a
  refine ⟨one,?_⟩
  rw [coefficient,one]
  omega

theorem follows {D t : Nat} (hd : 0 < D) (fit : width hb (coefficient hb t) ≤ D) :
    term b D t = multiple b D (coefficient hb t) := by
  induction t with
  | zero => simp [term,orbit,coefficient,multiple]
  | succ t ih =>
    have a := Middle.within hb (coefficient hb (t+1))
    have c := Nat.pow_le_pow_right (show 0 < b by omega) fit
    have bound : coefficient hb t < b^D := by
      rw [coefficient,advance] at a c
      omega
    have h := Middle.length_limit hb bound
    change next b (term b D t) = _
    rw [ih h,coefficient,addition hb hd h]

theorem crossing {D t : Nat} (hd : 0 < D) :
    term b D (t+1) = seed b (2*D) ↔
      width hb (coefficient hb t) = D ∧ coefficient hb t = rev b (coefficient hb t) := by
  let u := coefficient hb t
  have h := formula hb u
  constructor
  · intro a
    have e : term b D t < seed b (2*D) := by
      rw [←a]
      exact (Ordinary.increasing hb (positive hb hd) t).2
    obtain ⟨value,fit⟩ := below hb hd e
    change next b (term b D t) = seed b (2*D) at a
    rw [value,addition hb hd fit,←square hb] at a
    have v : advance hb u = b^D := by
      unfold multiple at a
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (positive hb hd) a)
    have same : width hb u = D := by
      change width hb u ≤ D at fit
      apply Classical.byContradiction
      intro miss
      have l := Nat.pow_le_pow_right (show 0 < b by omega) (show width hb u+1 ≤ D by omega)
      have m := Nat.mul_le_mul_left (b^width hb u) (show 2 ≤ b by omega)
      rw [Nat.pow_succ] at l
      have := Middle.within hb u
      omega
    rw [same,v] at h
    exact ⟨same,show u = rev b u by omega⟩
  · rintro ⟨len,pal⟩
    change width hb u = D at len
    change u = rev b u at pal
    rw [len,←pal] at h
    change next b (term b D t) = _
    rw [follows hb hd (Nat.le_of_eq len),addition hb hd (Nat.le_of_eq len)]
    rw [show advance hb u = b^D by omega,square hb]

include hb

theorem even_power (n : Nat) : b+1 ∣ b^(2*n)-1 := by
  have z : b+1 ∣ b^2-1 := by
    have a := Nat.mul_add (b+1) (b-1) 1
    rw [show b-1+1 = b by omega,Nat.mul_one,Nat.add_mul,Nat.one_mul] at a
    rw [Nat.pow_two,show b*b-1 = (b+1)*(b-1) by omega]
    exact Nat.dvd_mul_right _ _
  rw [Nat.pow_mul]
  apply Nat.dvd_trans z
  exact power_div (b:=b^2) (by have := Nat.pow_lt_pow_right hb (show 0 < 2 by decide); simpa using this) n

theorem odd_power (n : Nat) : b+1 ∣ b^(2*n+1)+1 := by
  have z := Nat.dvd_trans (even_power hb n) (Nat.dvd_mul_left _ b)
  have a := Nat.dvd_add z (Nat.dvd_refl (b+1))
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm b (b^_),←Nat.pow_succ] at a
  have h := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ 2*n+1 by omega)
  rw [Nat.pow_one] at h
  rwa [show b^(2*n+1)+1 = b^(2*n+1)-b+(b+1) by omega]

theorem mirror (w : Word b) : b+1 ∣ b^w.length*value w + fromLow w := by
  induction w with
  | nil => simp [value,fromLow]
  | cons x w ih =>
    have form : value (x::w) = x.val*b^w.length + value w := by
      simpa [show value [x] = x.val by simp [value,fromLow]] using value_append [x] w
    rw [form,List.length_cons,fromLow]
    have eq : b^(w.length+1)*(x.val*b^w.length+value w)+(x.val+b*fromLow w) =
        x.val*(b^(2*w.length+1)+1)+b*(b^w.length*value w+fromLow w) := by
      rw [show 2*w.length+1 = w.length+(w.length+1) by omega,Nat.pow_add b w.length (w.length+1),Nat.pow_succ]
      grind
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_trans (odd_power hb _) (Nat.dvd_mul_left _ _))
      (Nat.dvd_trans ih (Nat.dvd_mul_left _ _))

theorem plus_residue {t : Nat} (h : 2 ≤ t) : b+1 ∣ coefficient hb t+1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t = 1
    · subst t; exact (first_two hb).2.symm ▸ Nat.dvd_refl (b+1)
    let u := coefficient hb t
    have dv : b+1 ∣ u+1 := ih (by omega)
    have a := mirror hb (prefixWord hb u)
    rw [(value_total hb u).1,show (prefixWord hb u).length = width hb u from List.length_reverse] at a
    have s : b+1 ∣ b^width hb u*u+rev b u := by rw [Ordinary.reversal hb]; exact a
    have r := Nat.dvd_add (Nat.dvd_trans dv (Nat.dvd_mul_left _ (b^width hb u))) dv
    have z := Nat.dvd_sub r s
    have := formula hb u
    rw [Nat.mul_add,Nat.mul_one] at z
    rw [coefficient]
    change b+1 ∣ advance hb u+1
    rwa [show advance hb u+1 = b^width hb u*u+b^width hb u+(u+1)-
      (b^width hb u*u+rev b u) by omega]

theorem no_even {D t : Nat} (hd : 0 < D) (even : D%2 = 0) :
    term b D t ≠ seed b (2*D) := by
  cases t with
  | zero =>
    have s := (seed_length hb hd).1
    have a := (seed_length hb (D:=2*D) (by omega)).1
    change seed b D ≠ _
    intro e
    rw [e] at s; omega
  | succ t =>
    intro e
    have h := (crossing hb hd).mp e
    have a : b+1 ∣ b^D+1 := by
      have f := formula hb (coefficient hb t)
      rw [h.1,←h.2] at f
      have pos : 2 ≤ t+1 := by
        cases t with
        | zero =>
          have len : width hb (coefficient hb 0) = 0 := by simp [coefficient,width,digits]
          omega
        | succ t => omega
      rw [show b^D = coefficient hb (t+1) by rw [coefficient]; omega]
      exact plus_residue hb pos
    have v := even_power hb (D/2)
    rw [show 2*(D/2) = D by omega] at v
    have q := Nat.dvd_sub a v
    have := pow_pos hb D
    rw [show b^D+1-(b^D-1) = 2 by omega] at q
    have := Nat.le_of_dvd (by decide : 0 < 2) q
    omega

#print axioms Maximum.crossing
#print axioms Maximum.plus_residue
#print axioms Maximum.no_even
end Maximum
