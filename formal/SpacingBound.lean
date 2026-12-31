import SpacingSurvey
import SpacingBlocked

namespace DecimalRead.Template.Spacing
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {x i j k t n : Nat}
attribute [local irreducible] idAt tick safe gainBit trail timeOK

theorem decoded (h : 8 ≤ idAt x) (l : idAt x < 125) : read x = row (idAt x) 0 := by
  have u : ¬idAt x<8 := by omega
  simpa only [row,u,↓reduceIte] using matched l

theorem forced {x i : Nat} (h : idAt x=i) (l : 8≤i) (u : i<125) : read x = row i 0 := by
  rw [decoded (by omega) (by omega),h]

theorem short_time (w : Survey x n) (b : i≤n) (g : Gap (O x i) k)
    (z : idAt (O x i)=45) (l : 3<k) (p : hit (O x i) 3) : i=0 := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := (predecessor w b g.first).1 z
    have a := (forecast g).route 3 l p
    rw [z] at a
    have e1 := a 0 (by omega)
    have e2 := a 1 (by omega)
    have e3 := a 2 (by omega)
    have e4 := a 3 (by omega)
    simp only [Nat.reduceAdd,trail,decide_eq_true_eq] at e1 e2 e3 e4
    exact False.elim (short_block (at_pos w.positive i) (forced h (by decide) (by decide))
      ⟨forced z (by decide) (by decide),e1,e2,e3,e4,True.intro⟩)

theorem long_time (w : Survey x n) (b : i≤n) (g : Gap (O x i) k)
    (z : idAt (O x i)=50) (l : 7<k) (p : hit (O x i) 7) : i≤2 := by
  by_cases e : i≤2
  · exact e
  obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
  have h := (predecessor w b g.first).2.1 z
  have m := (predecessor w (t:=j+1) (by omega) (by rw [h]; decide +kernel)).2.2.1 h
  have u := (predecessor w (t:=j) (by omega) (by rw [m]; decide +kernel)).2.2.2 m
  have a := (forecast g).route 7 l p
  rw [z] at a
  have e1 := a 0 (by omega)
  have e2 := a 1 (by omega)
  have e3 := a 2 (by omega)
  simp only [Nat.reduceAdd,trail,decide_eq_true_eq] at e1 e2 e3
  exact False.elim (long_block (at_pos w.positive j) u
    ⟨forced m (by decide) (by decide),forced h (by decide) (by decide),
     forced z (by decide) (by decide),e1,e2,e3,True.intro⟩)

/-- Hit indices are zero-based input times. On the output side these
are the fourth, eighth, ninth and tenth terms. The start determines
which one, if any, can be palindromic. -/
theorem only (w : Survey x n) (lt : t<n) (p : hit x t) :
    (idAt x=45 ∧ t=3) ∨ (idAt x=50 ∧ t=7) ∨
    (idAt x=49 ∧ t=8) ∨ (idAt x=48 ∧ t=9) := by
  obtain ⟨i,k,a,b,l,g⟩ := cover w lt
  have e : hit (O x i) (t-i) := by
    unfold hit
    rw [shift,show i+(t-i+1)=t+1 by omega]
    exact p
  have u : t-i<k := by omega
  have h := ((forecast g).fits _ u).2 e
  rw [event,Bool.and_eq_true] at h
  have h := h.1
  rw [timeOK,decide_eq_true_eq] at h
  rcases h with ⟨z,v⟩|⟨z,v⟩
  · rw [v] at u e
    have y := short_time w (by omega) g z u e
    subst i
    exact Or.inl ⟨z,by omega⟩
  rw [v] at u e
  have y := long_time w (by omega) g z u e
  have r : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases r with rfl|rfl|rfl
  · exact Or.inr (Or.inl ⟨z,by omega⟩)
  · have f := (predecessor w (t:=0) (by omega) g.first).2.1 z
    exact Or.inr (Or.inr (Or.inl ⟨f,by omega⟩))
  have f := (predecessor w (t:=1) (by omega) g.first).2.1 z
  have m := (predecessor w (t:=0) (by omega) (by rw [f]; decide +kernel)).2.2.1 f
  exact Or.inr (Or.inr (Or.inr ⟨m,by omega⟩))

theorem atMostOne (w : Survey x n) (a : i<n) (b : j<n) (p : hit x i) (q : hit x j) : i=j := by
  have := only w a p
  have := only w b q
  omega

end DecimalRead.Template.Spacing
