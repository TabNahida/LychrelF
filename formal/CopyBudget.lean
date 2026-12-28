import CopyStep

/-!
Five units buy one extra pair of zeros. Three units are available per
addition, and the initial price is at most ten. Even when no blank pair
remains, the bound forces the next step to be free.
-/
namespace Guard.Budget
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
variable {n x k t : Nat}

theorem bound (s : Copies ten n x k) :
    potential n x k ≤ 10 ∧
    5 * cost n x k + price (refCode (next 10 x))
      (forecast n (width ten x+k) (upper ten x 0)).2 ≤ 3 + potential n x k := by
  have p := s.pos
  have len : 0 < width ten x := Middle.width_pos ten p
  have w := s.room
  have r := Middle.positive ten (n:=n) (by omega)
  let i := width ten x+k
  have c := allowed (Middle.outer_pos ten p) (qBound x 0) (qBound x 1)
    (qBound n i) (qBound n (i+1)) (qBound n (i+2)) (hiBound x 2) (hiBound n (i+3))
  dsimp only at c
  rw [outside p] at c
  change potential n x k ≤ 10 ∧
    5*(forecast n i (upper ten x 0)).1 + price (refCode (next 10 x))
      (forecast n i (upper ten x 0)).2 ≤ 3 + potential n x k at c
  rw [predicted n i _ r (hiBound x 0)] at c
  exact c

theorem follow (s : Copies ten n x k) (limit : (3*t+potential n x k)/5 ≤ k) :
    ∃ u, u ≤ k ∧ Copies ten (orbit 10 n t) (orbit 10 x t) (k-u) ∧
      5*u + potential (orbit 10 n t) (orbit 10 x t) (k-u) ≤ 3*t+potential n x k := by
  induction t with
  | zero => exact ⟨0,by omega,s,by simp [orbit]⟩
  | succ t ih =>
    obtain ⟨u,le,c,h⟩ := ih (by omega)
    have step := (bound c).2
    let a := orbit 10 n t
    let b := orbit 10 x t
    let j := k-u
    let d := cost a b j
    have ok : cost (orbit 10 n t) (orbit 10 x t) (k-u) ≤ k-u := by omega
    have rem : k-(u+d) = j-d := by unfold j; omega
    refine ⟨u+d, by unfold d a b j; omega, ?_, ?_⟩
    · rw [rem]
      exact preserved c ok
    · rw [midStep c ok] at step
      change 5*d+potential (next 10 a) (next 10 b) (j-d) ≤ 3+potential a b j at step
      change 5*u+potential a b j ≤ 3*t+potential n x k at h
      rw [rem]
      change 5*(u+d) + potential (next 10 a) (next 10 b) (j-d) ≤ _
      omega

theorem copies (s : Copies ten n x k) (limit : (3*t+10)/5 ≤ k) :
    Same ten (orbit 10 n t) (orbit 10 x t) (width ten (orbit 10 x t)) := by
  have z := (bound s).1
  obtain ⟨_,_,c,_⟩ := follow s (t:=t) (by omega)
  exact c.same

theorem avoids (s : Copies ten n x k) (safe : Avoid 10 x t)
    (limit : (3*t+10)/5 ≤ k) : Avoid 10 n t := by
  intro j p le pal
  have z := (bound s).1
  obtain ⟨_,_,c,_⟩ := follow s (t:=j) (by omega)
  apply safe j p le
  apply (pal_iff ten _).mpr
  intro i lt
  have o := c.same i lt
  have := c.room
  have := (pal_iff ten _).mp pal i (by omega)
  omega

theorem code196 : refCode 196 = 24 := by decide +kernel

theorem price196 (n k : Nat) : potential n 196 k ≤ 7 := by
  let i := width ten 196+k
  have m := parts196 (a:=pair ten n i) (b:=pair ten n (i+1)) (c:=pair ten n (i+2))
    (qBound n i) (qBound n (i+1)) (qBound n (i+2))
  have test : allBelow 28 (fun y => decide (price 24 y ≤ 7)) = true := by decide +kernel
  unfold potential
  rw [code196]
  exact of_decide_eq_true (every test m)
where
  parts196 {a b c : Nat} (p : a < 19) (q : b < 19) (r : c < 19) : center a b c < 28 := by
    have z := every (every (every checkedY r) q) p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at z
    exact z.1

theorem copies196 (s : Copies ten n 196 k) (limit : (3*t+7)/5 ≤ k) :
    Same ten (orbit 10 n t) (orbit 10 196 t) (width ten (orbit 10 196 t)) := by
  have h := price196 n k
  obtain ⟨_,_,c,_⟩ := follow s (t:=t) (by omega)
  exact c.same

#print axioms copies
#print axioms avoids
#print axioms copies196
end Guard.Budget
