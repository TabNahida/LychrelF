import TemplateScore
import TemplateCases

namespace DecimalRead.Template
open Guard.Budget (ten hiBound qBound)
open Middle (upper)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {x y i j k n r t : Nat}

attribute [local irreducible] idAt tick advance gainBit safe

theorem readScan {g a m : Bool} (hx : 0<x) (z : scan (read x) i g a m r = true)
    (b : n≤r) (v : idAt (O x n)<125) :
    idAt (O x n) = tick i n ∧
    (g = true ∧ ∀ t, t<n → G (O x t)=gainBit (tick i t)) ∧
    (n<r → a = true ∧ ∀ t, t<n → O x (t+1) ≠ Ordinary.rev 10 (O x (t+1))) ∧
    (n+2≤r → m = true ∧ ∀ t, 0<t → t≤n → idAt (O x t)<125) := by
  induction n generalizing x i r g a m with
  | zero =>
    have u : point (read x) i g a m r = true := by
      cases r with
      | zero => exact z
      | succ r =>
        simp only [scan,Bool.and_eq_true] at z
        exact z.1
    change idAt x<125 at v
    unfold idAt at v
    have neq : locate (read x) ≠ 125 := Nat.ne_of_lt v
    simp only [point,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
    have k := u.resolve_left neq
    have e : idAt (O x 0) = tick i 0 := by rw [tick]; unfold idAt; exact k.1.1.1
    exact ⟨e,⟨k.1.1.2,fun t h => by omega⟩,fun h =>
      ⟨k.1.2.resolve_left (by omega),fun t h => by omega⟩,fun h =>
      ⟨k.2.resolve_left (by omega),fun t h j => by omega⟩⟩
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [scan,Bool.and_eq_true] at z
      have e := extract z.2 (hiBound x 4)
      have f := actual hx
      rw [← f.1,← f.2] at e
      have vu : idAt (O (T x) n)<125 := by rw [along]; exact v
      have u := ih (pos hx) e (by omega) vu
      have q (j : Nat) : tick i (j+1) = tick (advance i) j := by
        rw [Nat.add_comm,plus,tick,tick]
      refine ⟨?_,?_,?_,?_⟩
      · rw [←along,q]
        exact u.1
      · obtain ⟨c,d⟩ := u.2.1
        simp only [Bool.and_eq_true,beq_iff_eq] at c
        refine ⟨c.1,?_⟩
        intro t h
        cases t with
        | zero => rw [tick]; exact c.2
        | succ t => rw [←along,q]; exact d t (by omega)
      · intro h
        obtain ⟨c,d⟩ := u.2.2.1 (by omega)
        simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at c
        refine ⟨c.1,?_⟩
        intro t h
        cases t with
        | zero => exact fun pal => c.2 (align pal)
        | succ t => rw [←along]; exact d t (by omega)
      intro h
      obtain ⟨c,d⟩ := u.2.2.2 (by omega)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at c
      refine ⟨c.1,?_⟩
      rintro (_|t) t0 h
      · omega
      by_cases ht : t=0
      · subst t; unfold idAt; exact c.2
      rw [←along]; exact d t (by omega) (by omega)

theorem certainty (hx : 0<x) (q : safe (idAt x))
    (v : idAt (O x n)<125) (b : n≤7) :
    idAt (O x n) = tick (idAt x) n ∧
    (∀ t, t<n → G (O x t) = gainBit (tick (idAt x) t)) ∧
    (n≤6 → ∀ t, t<n → O x (t+1) ≠ Ordinary.rev 10 (O x (t+1))) ∧
    (n≤5 → ∀ t, t≤n → idAt (O x t)<125) := by
  have h : idAt x<125 := by unfold safe at q; omega
  have c := probed h
  simp only [probe,q,decide_true,Bool.not_true,Bool.false_or] at c
  let d := if idAt x<8 then (read x).d else 0
  have size : d < if idAt x<8 then 19 else 1 := by
    unfold d; split
    · exact qBound x 3
    decide
  have w : read x = row (idAt x) d := by
    by_cases l : idAt x < 8
    · simpa only [d,l,↓reduceIte] using matched h
    simpa only [d,row,l,↓reduceIte] using matched h
  have k := extract c size
  rw [←w] at k
  have r := readScan hx k b v
  refine ⟨r.1,r.2.1.2,fun p => (r.2.2.1 (by omega)).2,?_⟩
  rintro p (_|t) e
  · exact h
  exact (r.2.2.2 (by omega)).2 _ (by omega) e

theorem propagates (q : safe i) (n : Nat) : safe (tick i n) := by
  induction n with
  | zero => rw [tick]; exact q
  | succ n ih =>
    have h : tick i n < 125 := by unfold safe at ih; omega
    rw [tick]
    exact ((facts h).2.2.1 ih).1

/-- At least one of the next six terms has a label, at every time.
Only the first label has to be checked for safety. -/
def frequent (x : Nat) :=
  ∀ t, ∃ n, 0<n ∧ n≤6 ∧ idAt (O x (t+n))<125

theorem noHit (hx : 0<x) (q : safe (idAt x)) (f : frequent x) (t : Nat) :
    O x (t+1) ≠ Ordinary.rev 10 (O x (t+1)) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    obtain ⟨n,p,l,v⟩ := f 0
    rw [Nat.zero_add] at v
    have c := certainty hx q v (by omega)
    by_cases e : t<n
    · exact c.2.2.1 l t e
    have b : safe (idAt (O x n)) := by rw [c.1]; exact propagates q n
    have r : frequent (O x n) := by
      intro j
      obtain ⟨k,a,d,u⟩ := f (n+j)
      exact ⟨k,a,d,by rw [shift,←Nat.add_assoc]; exact u⟩
    have z := ih (t-n) (by omega) (at_pos hx n) b r
    rwa [shift,show n+(t-n+1)=t+1 by omega] at z

theorem certificate (hx : 0<x) (q : safe (idAt x)) (f : frequent x) :
    Coded.Lychrel ten (T x) := by
  apply (Ordinary.equivalence ten _).mpr
  refine ⟨pos hx,fun t => ?_⟩
  change O (T x) t ≠ Ordinary.rev 10 (O (T x) t)
  rw [along]
  exact noHit hx q f t

end DecimalRead.Template
