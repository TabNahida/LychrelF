import MaximumShort

/-! A three-digit calculation distinguishes power-of-two bases. -/
namespace Maximum
open Coded
open Ordinary (orbit rev)
open Middle (width next)

variable {b r p : Nat} (hb : 1 < b)

def tri (b p : Nat) := p*b^2 + (b-p)

theorem triple (pos : 0 < p) (lt : p < b) :
    width hb (tri b p) = 3 ∧ rev b (tri b p) = (b-p)*b^2+p := by
  have ok : PowerAncestors.canonical b [p,0,b-p] := by
    simp [PowerAncestors.canonical,PowerBases.allowed]; omega
  have read : tri b p = PowerBases.read b [p,0,b-p] := by simp [tri,PowerBases.read]
  rw [read,PowerAncestors.reverse hb ok]
  constructor
  · have e := congrArg List.length (PowerAncestors.encoded hb ok)
    simpa [PowerBases.asWord,width] using e
  · simp [PowerBases.read]

theorem triple_step (pos : 0 < p) (lt : p < b) :
    advance hb (tri b p) + 2*p = 2*p*b^2 + b := by
  have h := formula hb (tri b p)
  rw [(triple hb pos lt).1,(triple hb pos lt).2] at h
  have e := Nat.add_mul (b-p) p (b^2)
  rw [Nat.sub_add_cancel (by omega),Nat.mul_comm b (b^2),←Nat.pow_succ] at e
  rw [Nat.mul_assoc 2 p]
  unfold tri at h ⊢
  rw [show Nat.succ 2 = 3 by rfl] at e
  omega

theorem three_at {r : Nat} (lt : 2^r < b) :
    coefficient hb (r+3) = tri b (2^r) := by
  induction r with
  | zero =>
    have ok : PowerAncestors.canonical b [1,0] := by
      simp [PowerAncestors.canonical,PowerBases.allowed]; omega
    have read : b = PowerBases.read b [1,0] := by simp [PowerBases.read]
    have a : width hb b = 2 := by
      have e := congrArg List.length (PowerAncestors.encoded hb ok)
      rw [←read] at e
      simpa [PowerBases.asWord,width] using e
    have v : rev b b = 1 := by
      have e := PowerAncestors.reverse hb ok
      rw [←read] at e
      simpa [PowerBases.read] using e
    have h := formula hb b
    rw [a,v] at h
    rw [show 0+3 = 2+1 by decide,coefficient,(first_two hb).2,Nat.pow_zero,tri,Nat.one_mul]
    omega
  | succ r ih =>
    have a := Nat.two_pow_pos r
    rw [Nat.pow_succ] at lt ⊢
    have l : 2^r < b := by omega
    have h := triple_step hb a l
    rw [show r+1+3 = r+3+1 by omega,coefficient,ih l,Nat.mul_comm (2^r) 2]
    unfold tri at h ⊢
    omega

include hb in
theorem exact_power {r : Nat} (eq : b = 2^(r+1)) :
    term b 3 (r+4) = seed b 6 := by
  have e : b = 2*2^r := by rw [eq,Nat.pow_succ]; omega
  have h := Nat.two_pow_pos r
  have lo : 2^r < b := by omega
  have tri := three_at hb lo
  have z := triple hb h lo
  apply (crossing hb (D:=3) (t:=r+3) (by decide)).mpr
  rw [tri,z.2,show b-2^r = 2^r by omega]
  exact ⟨z.1,by unfold Maximum.tri; rw [show b-2^r = 2^r by omega]⟩

include hb in
theorem pass (lo : 2^r < b) (hi : b < 2^(r+1)) :
    term b 3 (r+3) < seed b 6 ∧ seed b 6 < term b 3 (r+4) := by
  have p := Nat.two_pow_pos r
  have h := triple hb p lo
  have fit : width hb (coefficient hb (r+3)) ≤ 3 := by rw [three_at hb lo,h.1]; omega
  have e := follows hb (D:=3) (by decide) fit
  have z : term b 3 (r+4) = multiple b 3 (advance hb (coefficient hb (r+3))) := by
    change next b (term b 3 (r+3)) = _
    rw [e,addition hb (by decide) fit]
  have a := triple_step hb p lo
  rw [Nat.pow_succ] at hi
  have div : b^3 < advance hb (tri b (2^r)) := by
    have l := Nat.mul_le_mul_right (b^2) (show b+1 ≤ 2*2^r by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm b _,←Nat.pow_succ] at l
    rw [show Nat.succ 2 = 3 by rfl] at l
    have t := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ 2 by decide)
    rw [Nat.pow_one] at t
    omega
  have s := Middle.within hb (tri b (2^r))
  rw [h.1] at s
  change _ < seed b (2*3) ∧ seed b (2*3) < _
  rw [e,z,three_at hb lo,←square hb 3]
  exact ⟨Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ s) (positive hb (by decide)),
    Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ div) (positive hb (by decide))⟩

include hb in
theorem triple_iff : (∃ t, term b 3 t = seed b 6) ↔ ∃ r, b = 2^(r+1) := by
  constructor
  · rintro ⟨t,hit⟩
    have lo := Nat.log2_self_le (n:=b) (by omega)
    have hi := Nat.lt_log2_self (n:=b)
    by_cases h : b = 2^b.log2
    · cases e : b.log2 with
      | zero => rw [e,Nat.pow_zero] at h; omega
      | succ r => exact ⟨r,by rw [e] at h; exact h⟩
    have jumped := pass hb (show 2^b.log2 < b by omega) hi
    have mono (i j : Nat) (u : i ≤ j) : term b 3 i ≤ term b 3 j := by
      induction j with
      | zero => rw [show i=0 by omega]; exact Nat.le_refl _
      | succ j ih =>
        by_cases eq : i = j+1
        · rw [eq]; exact Nat.le_refl _
        exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt
          (Ordinary.increasing hb (positive hb (D:=3) (by decide)) j).2)
    rcases Nat.lt_or_ge t (b.log2+4) with l|l
    · have := mono t (b.log2+3) (by omega); omega
    · have := mono _ _ l; omega
  · rintro ⟨r,eq⟩
    exact ⟨r+4,exact_power hb eq⟩

theorem log_delay {D t : Nat} (base : 4 ≤ b) (d : 2 ≤ D) (time : 0 < t)
    (pal : term b D t = rev b (term b D t)) :
    2*D + b.log2 ≤ t+3 := by
  have hb : 1 < b := by omega
  by_cases two : D = 2
  · subst D
    have a := two_maximal base
    have lower : b.log2+3 ≤ t := by
      apply Classical.byContradiction; intro h
      exact a.2.2 t time (by omega) pal
    omega
  have lo := Nat.log2_self_le (n:=b) (by omega)
  by_cases h : b = 2^b.log2
  · obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (show b.log2 ≠ 0 by
      intro z; rw [z,Nat.pow_zero] at h; omega)
    rw [e] at h ⊢
    by_cases three : D = 3
    · subst D
      have a := Repdigits.three_digits base h
      have lower : r+4 ≤ t := by
        apply Classical.byContradiction; intro h
        exact a.2.2 t time (by omega) pal
      omega
    exact False.elim (((Repdigits.classification h D).mpr ⟨base,by omega⟩).2 t time pal)
  have l : 2^b.log2 < b := by omega
  have sz : width hb (coefficient hb (b.log2+3)) = 3 := by
    rw [three_at hb l,(triple hb (Nat.two_pow_pos _) l).1]
  have upper : 5 ≤ b := by
    by_cases u : b = 4
    · subst b; exact False.elim (h (by decide))
    omega
  have := boost hb upper (by omega) time pal (by omega : 3 ≤ D) sz
  omega

#print axioms Maximum.triple_iff
#print axioms Maximum.log_delay
end Maximum
