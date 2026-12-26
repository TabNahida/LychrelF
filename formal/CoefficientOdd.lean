import CoefficientPairs

/-! An odd coefficient in an odd base cannot lead to a palindromic
coefficient in this orbit, whether its width increases or stays fixed. -/
namespace Maximum.Aux
open Middle (width low high)
open Coded
variable {b : Nat} (hb : 1 < b)

theorem centre (odd : b%2 = 1) {u : Nat} (pos : u%2 = 1)
    (same : ∀ i, i < width hb u → low hb u i % 2 = high hb u i % 2) :
    ∃ k, width hb u = k+k+1 ∧ low hb u k % 2 = 1 := by
  let f := fun i => fromLow ((digits hb u).drop i)
  let g := width hb u
  have eq (i : Nat) : f i % 2 = (low hb u i % 2 + f (i+1) % 2) % 2 := by
    unfold f low
    rw [Middle.split _ i,Nat.add_mod,Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod]
  have diff (i : Nat) (lt : i+i ≤ g) : f i % 2 ≠ f (g-i) % 2 := by
    induction i with
    | zero =>
      have head : f 0 = u := by
        unfold f; rw [List.drop_zero]; exact (EndpointGrowth.standard_form hb _).1
      have last : f g = 0 := by
        unfold f g width; rw [List.drop_eq_nil_of_le (Nat.le_refl _),fromLow]
      rw [head,Nat.sub_zero,last,pos]; decide
    | succ i ih =>
      have r := ih (by omega)
      have x := eq i
      have y := eq (g-(i+1))
      rw [show g-(i+1)+1 = g-i by omega] at y
      have highDigit : high hb u i = low hb u (g-(i+1)) := by
        rw [show g-(i+1) = width hb u - 1 - i by unfold g; omega]
        exact Middle.reflected _ (show i < width hb u by change i < g; omega)
      have z := same i (by change i < g; omega)
      rw [highDigit] at z
      omega
  let k := g/2
  have h := diff k (by unfold k; omega)
  have len : g = k+k+1 := by
    by_cases a : g-k = k
    · exact False.elim (h (by rw [a]))
    unfold k at *
    omega
  rw [show g-k = k+1 by omega] at h
  have := eq k
  exact ⟨k,len,by omega⟩

theorem odd_term (odd : b%2 = 1) {t : Nat} (pos : 0 < t) :
    coefficient hb t % 2 = 1 := by
  have z := Nat.dvd_trans (show 2 ∣ b-1 by omega) (residue hb pos)
  have := nonzero hb pos
  omega

theorem pal_centre (odd : b%2 = 1) {u : Nat} (pos : u%2 = 1)
    (pal : u = Ordinary.rev b u) :
    ∃ k, width hb u = k+k+1 ∧ low hb u k % 2 = 1 := by
  apply centre hb odd pos
  intro i _
  have e : low hb u i = high hb u i :=
    congrArg (fun w => Middle.atPos w i) ((Ordinary.palindrome hb u).mp pal)
  rw [e]

theorem stay {u k : Nat} (odd : b%2 = 1) (sz : width hb u = k+k+1) :
    low hb (advance hb u) k % 2 = 0 := by
  have fit : k < width hb u := by omega
  have e : high hb u k = low hb u k := by
    unfold high low
    rw [Middle.reflected _ fit,
      show (digits hb u).length-1-k=k by change width hb u-1-k=k; omega]
  have h := column hb u fit
  rw [e] at h
  have := bit hb u k
  have := bit hb u (k+1)
  have lim : low hb (advance hb u) k < b := Middle.small hb _ _
  rcases (show carry hb u (k+1) = 0 ∨ carry hb u (k+1) = 1 by omega) with t|t <;>
    simp only [t,Nat.mul_one,Nat.mul_zero] at h <;> omega

theorem after_one (odd : b%2 = 1) {t : Nat} (pos : 0 < t) :
    coefficient hb (t+1) ≠ Ordinary.rev b (coefficient hb (t+1)) := by
  let u := coefficient hb t
  intro eq
  obtain ⟨k,sz,centreOdd⟩ := pal_centre hb odd (odd_term hb odd (by omega : 0 < t+1)) eq
  rw [coefficient] at eq sz centreOdd
  have h := terminal hb u
  have := bit hb u (width hb u)
  change width hb (advance hb u) = k+k+1 at sz
  by_cases fixed : width hb u = k+k+1
  · have := stay hb odd fixed
    change low hb (advance hb u) k % 2 = 1 at centreOdd
    omega
  have up : width hb (advance hb u) = width hb u + 1 := by omega
  have same (i : Nat) (lt : i < width hb u) : low hb u i % 2 = high hb u i % 2 := by
    have := extremes hb (u:=u) eq up lt
    omega
  obtain ⟨j,e,_⟩ := centre hb odd (odd_term hb odd pos) same
  change width hb u = j+j+1 at e
  omega

#print axioms Maximum.Aux.after_one
end Maximum.Aux
