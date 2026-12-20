import EarlyCost

/-!
Sharp traces. If a trajectory collects all scheduled visits it cannot
afford to change the position of a visit or a digit growth.
-/
namespace FourPhase.Early
open Orbit Ordinary
abbrev term (n t : Nat) := orbit 10 n t

theorem pos_step {n : Nat} (p : 0 < n) (t : Nat) : 0 < term n t :=
  (increasing (b:=10) (by decide) p t).1

theorem end_carry {n : Nat} (p : 0 < n) :
    h n 0 = δ n ∧ (δ n = 1 → y (next n) 0 = 1) := by
  have d := size_step n
  exact terminal n (δ:=δ n) (by unfold δ; omega)
    (by change size (next n) = size n + δ n; unfold δ; omega)
    (leading (by unfold next; omega))

theorem transition {n : Nat} (p : 0 < n) :
    (view n).inc (h n 3) = δ n ∧ (view n).move (h n 3) = view (next n) := by
  have z := end_carry p
  have br := Triple.bridge (x:=x n) (y:=y n) (u:=x (next n)) (v:=y (next n))
    (h:=h n) (c:=carry (dec n)) (fun _ => bit_bound _ _) rfl (fun _ => ⟨small _ _,small _ _⟩)
    (fun j _ => column n j) (fun j _ => by rw [z.1]; exact Prefix.high_all n j)
    (fun h => z.2 (by omega))
  rw [z.1] at br
  exact br

theorem state {n : Nat} (p : 0 < n) : (view n).Good :=
  Triple.good (fun _ => ⟨small _ _,small _ _⟩) (leading p)

def credit (n i : Nat) := fund (view n) i

theorem limits (ok : Checks) {n : Nat} (p : 0 < n) :
    credit n 0 = 512 ∧ 512 ≤ credit n 12 ∧ 512 ≤ credit n 16 ∧
    credit n 18 = 512 ∧ credit n 26 = 512 :=
  of_decide_eq_true (local_checks ok (state p)).1

theorem one (ok : Checks) {n i : Nat} (p : 0 < n) (l : i < 26) :
    40*hit (next n) + wrong i (hit (next n)) (δ n) + credit (next n) (i+1) ≤
       40*marks i + credit n i := by
  obtain ⟨x,y⟩ := transition p
  have b : h n 3 ≤ 1 := bit_bound ..
  have z := detectable n
  rw [← y] at z
  have a := fee ok (state p) b l z
  rw [x,y] at a
  exact a

def expected (s : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => expected s t + marks (s+t)

def deviations (n s : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => deviations n s t + wrong (s+t) (hit (term n (t+1))) (δ (term n t))

def Follows (n s t : Nat) :=
  ∀ i, i < t → hit (term n (i+1)) = marks (s+i) ∧ δ (term n i) = shifts (s+i)

theorem telescope (ok : Checks) {n : Nat} (p : 0 < n) (s t : Nat) (l : s+t ≤ 26) :
    40*hits n t + deviations n s t + credit (term n t) (s+t) ≤
      40*expected s t + credit n s := by
  induction t with
  | zero => simp [hits,expected,deviations,term,orbit]
  | succ t ih =>
    have := ih (by omega)
    have k := one ok (pos_step p t) (show s+t < 26 by omega)
    rw [hits,deviations,expected,show orbit 10 n (t+1) = next (term n t) by rfl,
        show term n (t+1) = next (term n t) by rfl, show s+(t+1)=s+t+1 by omega]
    omega

theorem zero_deviations {n s t : Nat} (h : deviations n s t = 0) : Follows n s t := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    rw [deviations] at h
    intro i hi
    by_cases e : i=t
    · rw [e]
      unfold wrong at h
      split at h <;> split at h <;> omega
    · exact ih (by omega) i (by omega)

theorem tight (ok : Checks) {n s t : Nat} (p : 0 < n) (l : s+t ≤ 26)
    (start : credit n s ≤ 512) (stop : 512 ≤ credit (term n t) (s+t))
    (reach : expected s t ≤ hits n t) :
    hits n t = expected s t ∧ Follows n s t := by
  have := telescope ok p s t l
  exact ⟨by omega, zero_deviations (by omega)⟩

theorem symmetric {n : Nat} (p : hit n = 1) : x n = y n := by
  unfold hit at p
  split at p
  · rename_i e
    have h : dec n = (dec n).reverse := (palindrome (by decide) n).mp e
    unfold x y; rw [← h]
  · contradiction

def input (n : Nat) : Triple := ⟨y n 0,y n 1,y n 2⟩

theorem virtual {n : Nat} (p : 0 < n) (pal : hit n = 1) :
    (input n).Good ∧ (input n).move 0 = view n ∧
    (input n).inc 0 = 0 ∧ (input n).mirror (view n) = 1 := by
  have l := leading p
  have a : y n 0 < 10 := small ..
  have b : y n 1 < 10 := small ..
  have c : y n 2 < 10 := small ..
  unfold input view Triple.Good Triple.move Triple.inc Triple.hi₁ Triple.hi₂ Triple.mirror Triple.read
  rw [symmetric pal]
  dsimp only
  rw [ite_eq_left (by omega)]
  simp only [Triple.mk.injEq]
  split <;> omega

theorem opening (ok : Checks) {n s : Nat} (p : 0 < n) (pal : hit n = 1)
    (hs : s = 0 ∨ s = 18) : credit n (s+1) ≤ 512 := by
  obtain ⟨g,w,i,h⟩ := virtual p pal
  have u := of_decide_eq_true (local_checks ok g).1
  have t : fund (input n) s = 512 := by rcases hs with rfl|rfl; exact u.1; exact u.2.2.2.1
  rw [←w] at h
  have k := fee ok g (Nat.zero_le 1) (show s < 26 by omega) (show 1 ≤ _ by rw [h]; decide)
  rw [w,i,t] at k
  have a : marks s = 1 := by rcases hs with rfl|rfl <;> decide
  rw [a] at k
  unfold credit
  omega

#print axioms FourPhase.Early.transition
#print axioms FourPhase.Early.telescope
#print axioms FourPhase.Early.tight
#print axioms FourPhase.Early.virtual
#print axioms FourPhase.Early.opening
end FourPhase.Early
