import TemplateCheck

namespace DecimalRead.Template
open Guard.Budget (ten)
open Middle (pair)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {x y t u k i n : Nat}
attribute [local irreducible] idAt cycle advance gainBit

/-- On a finite interval observe both endpoints, allowing isolated holes inside. -/
def covered (x n : Nat) :=
  0<x ∧ idAt x<125 ∧ idAt (O x n)<125 ∧
    ∀ t, t<n → idAt (O x t)<125 ∨ idAt (O x (t+1))<125

theorem fill (f : covered x n) (h : t≤n) : idAt (O x t)<125 := by
  cases t with
  | zero => exact f.2.1
  | succ t =>
    by_cases e : t+1=n
    · rw [e]; exact f.2.2.1
    rcases f.2.2.2 t (by omega) with a|a
    · rcases f.2.2.2 (t+1) (by omega) with b|b
      · exact b
      exact bridge (at_pos f.1 t) a b
    exact a

theorem walk (f : covered x n) (h : t≤n) : idAt (O x t) = tick (idAt x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have b := (single (at_pos f.1 t) (fill f (show t≤n by omega)) (fill f h)).1
    rw [ih (by omega)] at b
    exact b

theorem growth (f : covered x n) (h : t<n) :
    G (O x t) = gainBit (tick (idAt x) t) := by
  rw [←walk f (show t≤n by omega)]
  exact (single (at_pos f.1 t) (fill f (show t≤n by omega)) (fill f h)).2.1

theorem plus (i t u : Nat) : tick i (t+u) = tick (tick i t) u := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg advance ih

theorem periodic (f : covered x n) (h : t + cycle (idAt x) ≤ n) :
    idAt (O x (t+cycle (idAt x))) = idAt (O x t) := by
  rw [walk f h,walk f (show t≤n by omega),Nat.add_comm,plus,(facts f.2.1).2.1]

theorem sums (h : idAt x < 125) (e : idAt x = idAt y)
    (k : Nat) (size : k≤3 ∨ (k≤4 ∧ 8≤idAt x)) : same x y k := by
  have v : idAt y<125 := e ▸ h
  have a := matched h
  have b := matched v
  rw [←e] at b
  have a0 : A x = A y := (congrArg Four.a a).trans (congrArg Four.a b).symm
  have a1 : B x = B y := (congrArg Four.b a).trans (congrArg Four.b b).symm
  have a2 : C x = C y := (congrArg Four.c a).trans (congrArg Four.c b).symm
  rintro (_|(_|(_|j))) hj
  · exact a0
  · exact a1
  · exact a2
  have large : ¬ idAt x<8 := by omega
  have z := congrArg Four.d a
  have w := congrArg Four.d b
  simp only [row,large,↓reduceIte] at z w
  have e3 : j=0 := by omega
  subst j
  exact z.trans w.symm

theorem stable : each 125 (fun i => decide (8≤i → 8≤advance i)) = true := by decide +kernel

theorem nextLarge (h : 8≤i) (lt : i<125) : 8≤advance i :=
  (of_decide_eq_true (extract stable lt)) h

theorem large (f : covered x n) (h : t≤n) (b : 8≤idAt x) : 8≤idAt (O x t) := by
  induction t with
  | zero => exact b
  | succ t ih =>
    have u := fill f (show t≤n by omega)
    have m : idAt (O x (t+1)) = advance (idAt (O x t)) :=
      (single (at_pos f.1 t) u (fill f h)).1
    rw [m]
    exact nextLarge (ih (by omega)) u

theorem repeatEnds (f : covered x n) (h : t + cycle (idAt x) + 1 ≤ n)
    (size : k≤3 ∨ (k≤4 ∧ 8≤idAt x)) :
    Guard.Same ten (O x (t+cycle (idAt x)+1)) (O x (t+1)) k := by
  apply literal (x:=O x (t+cycle (idAt x))) (y:=O x t)
  · exact sums (fill f (by omega)) (periodic f (by omega)) k
      (size.imp_right fun e => ⟨e.1,large f (by omega) e.2⟩)
  have q : idAt (O x (t+cycle (idAt x)+1)) = idAt (O x (t+1)) := by
    rw [Nat.add_right_comm]; exact periodic f (by omega)
  exact sums (fill f h) q k (size.imp_right fun e => ⟨e.1,large f h e.2⟩)

/-- Even observations suffice. This is an assumption about *all* even times. -/
def sampled (x : Nat) := 0<x ∧ ∀ j, idAt (O x (2*j)) < 125

theorem full (f : sampled x) (t : Nat) : idAt (O x t) < 125 := by
  by_cases e : t=2*(t/2)
  · rw [e]; exact f.2 _
  have b := f.2 (t/2+1)
  rw [show 2*(t/2+1) = 2*(t/2)+2 by omega] at b
  have z : idAt (O x (2*(t/2)+1)) < 125 := bridge (at_pos f.1 _) (f.2 (t/2)) b
  rwa [show 2*(t/2)+1 = t by omega] at z

theorem safeAt (f : sampled x) (h : safe (idAt x)) (t : Nat) : safe (idAt (O x t)) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have e : idAt (O x (t+1)) = advance (idAt (O x t)) :=
      (single (at_pos f.1 _) (full f t) (full f (t+1))).1
    rw [e]
    exact ((facts (full f t)).2.2.1 ih).1

theorem avoid (f : sampled x) (h : safe (idAt x)) (t : Nat) :
    O x (t+1) ≠ Ordinary.rev 10 (O x (t+1)) := by
  have q := single (at_pos f.1 t) (full f t) (full f (t+1))
  exact fun pal => ((facts (full f t)).2.2.1 (safeAt f h t)).2 (q.2.2 pal)

theorem tail (f : sampled x) (h : safe (idAt x)) : Coded.Lychrel ten (T x) := by
  apply (Ordinary.equivalence ten _).mpr
  refine ⟨pos f.1,fun t => ?_⟩
  change O (T x) t ≠ Ordinary.rev 10 (O (T x) t)
  rw [along]
  exact avoid f h t

end DecimalRead.Template
