import MaximumFactor

/-!
A four-valued upper potential for the outside digit sum, valid for
every base at least five. Together with the factor obstruction it gives
a time bound on every post-start palindrome of a maximal repdigit.
-/
namespace Maximum
open Coded
open Middle (width pair low high lower upper next)
open Ordinary (orbit)
variable {b : Nat} (hb : 1 < b)

def rate (b s : Nat) : Nat :=
  if s < 2 then 0 else if s < 4 ∨ s = b then 1 else if s < b+3 then 2 else 3

def score (n : Nat) := rate b (pair hb n 0)

theorem rate_max (n : Nat) : score hb n ≤ 3 := by
  unfold score rate
  repeat' first | omega | split

theorem rate_move {g s w : Nat} (base : 5 ≤ b) (pos : 0 < s) (small : s+2 ≤ 2*b)
    (edge : (g = 0 ∧ s < b ∧ w ≤ 2*s+1) ∨
            (g = 1 ∧ b ≤ s ∧ w+b = s+1) ∨ (g = 1 ∧ s+1 = b ∧ w = b)) :
    2*g+rate b w ≤ 1+rate b s := by
  unfold rate
  rcases edge with e|e|e <;> repeat' first | omega | split

theorem step_rate {n : Nat} (base : 5 ≤ b) (p : 0 < n) :
    2*width hb (next b n)+score hb (next b n) ≤ 1+2*width hb n+score hb n := by
  have a := Middle.low_column hb n 0
  have h := Middle.high_column hb n 0 (Middle.width_pos hb p)
  have g := Middle.grows hb n p
  have u := Middle.lo_bit hb n (0+1)
  have v := Middle.hi_bit hb n 0
  have f := Middle.hi_bit hb n (0+1)
  have x : low hb (next b n) 0 < b := Middle.small hb _ _
  have y : high hb (next b n) (upper hb n 0) < b := Middle.small hb _ _
  have l : low hb n 0 < b := Middle.small hb _ _
  have r : high hb n 0 < b := Middle.small hb _ _
  have z : lower hb n 0 = 0 := rfl
  rw [Nat.zero_add (upper hb n 0)] at h
  have small : pair hb n 0 + 2 ≤ 2*b := by unfold pair; omega
  suffices 2*upper hb n 0+score hb (next b n) ≤ 1+score hb n by omega
  apply rate_move base (Middle.outer_pos hb p) small
  unfold pair at *
  rcases v with ⟨q,k⟩|⟨q,k⟩
  · rw [q] at h y
    omega
  · have := g.2 q
    omega

theorem growth {m : Nat} (base : 5 ≤ b) (p : 0 < m) (t : Nat) :
    2*width hb (orbit b m t)+score hb (orbit b m t) ≤ t+2*width hb m+score hb m := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have := step_rate hb base (Ordinary.increasing hb p t).1
    change 2*width hb (next b (orbit b m t))+score hb (next b (orbit b m t)) ≤ _
    omega

theorem seed_length {D : Nat} (d : 0 < D) :
    width hb (seed b D) = D ∧ score hb (seed b D) = rate b (2*(b-1)) := by
  have s : value (fill hb D) = seed b D := by have := fill_val hb D; unfold seed; omega
  have top0 : 0 < lead (fill hb D) := by
    cases D with
    | zero => omega
    | succ n => simp [lead,fill,List.replicate_succ,top]; omega
  have std := (correct hb _ top0).2
  rw [s] at std
  unfold width score pair low high
  rw [std]
  cases D with
  | zero => omega
  | succ n =>
    simp only [fill,List.length_replicate,List.reverse_replicate]
    have h : Middle.atPos (List.replicate (n+1) (top hb)) 0 = b-1 := by
      simp [Middle.atPos,List.replicate_succ,top]
    rw [h,show b-1+(b-1) = 2*(b-1) by omega]
    exact ⟨True.intro,rfl⟩

theorem pal_score {n : Nat} (p : 0 < n) (pal : n = Ordinary.rev b n) : 1 ≤ score hb n := by
  have e : low hb n 0 = high hb n 0 :=
    congrArg (fun w => Middle.atPos w 0) ((Ordinary.palindrome hb n).mp pal)
  have y := Middle.leading hb p
  unfold score rate pair
  repeat' first | omega | split

theorem delay {t D : Nat} (base : 5 ≤ b) (hd : 0 < D) (ht : 0 < t)
    (pal : term b D t = Ordinary.rev b (term b D t)) : 2*D ≤ t := by
  have hb : 1 < b := by omega
  have ws := seed_length hb hd
  have wd := seed_length hb (D:=2*D) (by omega)
  have p : 0 < term b D t := (Ordinary.increasing hb (positive hb hd) t).1
  have h : 2*width hb (term b D t)+score hb (term b D t) ≤
      t+2*width hb (seed b D)+score hb (seed b D) := growth hb base (positive hb hd) t
  by_cases eq : term b D t = seed b (2*D)
  · rw [eq] at h
    omega
  have bigger : seed b (2*D) < term b D t := by
    apply Classical.byContradiction
    intro z
    exact no_early hb (by omega) hd ht (by omega) pal
  have longer : 2*D < width hb (term b D t) := by
    apply Classical.byContradiction
    intro v
    have := Nat.pow_le_pow_right (show 0 < b by omega)
        (show width hb (term b D t) ≤ 2*D by omega)
    have := Middle.within hb (term b D t)
    unfold seed at bigger
    omega
  have := rate_max hb (seed b D)
  have := pal_score hb p pal
  omega

#print axioms Maximum.growth
#print axioms Maximum.delay
end Maximum
