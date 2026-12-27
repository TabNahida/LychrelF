import ScaleBound

/-! A sufficiently isolated arbitrary block fits the schedule. The two
possible colors record the palindrome bit at the unique landing time. -/
namespace ScaleDigits

variable {a b k L : Nat} {u v w : Row} {e : Beat} {es : List Beat}

def Space (b : Nat) (u : Row) (es : List Beat) :=
  ∀ i, i<es.length → mass b u * load b (es.take i) < b^(u.length + gains es i)

inductive Free (b : Nat) : Row → List Beat → Row → Prop where
  | nil (u : Row) : Free b u [] u
  | step {u v w : Row} {e : Beat} {es : List Beat} (ok : legal b v) (transition : Inner b e u v)
      (rest : Free b v es w) : Free b u (e::es) w

theorem load_pos (b : Nat) (es : List Beat) : 0 < load b es := by
  induction es with
  | nil => simp [load]
  | cons e es ih =>
    rw [load,List.map_cons,List.prod_cons]
    exact Nat.mul_pos (by omega) ih

theorem free_run (hb : 1<b) (ok : legal b u) (room : Space b u es) :
    ∃ v, Free b u es v := by
  induction es generalizing u with
  | nil => exact ⟨u,.nil _⟩
  | cons e es ih =>
    have bound : mass b u < b^u.length := by
      simpa [load,gains] using room 0 (by simp)
    obtain ⟨v,vv,turn,ineq⟩ := buffer_step hb ok bound e
    have sub : Space b v es := by
      intro i hi
      have lim := room (i+1) (by simpa using hi)
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ineq)
      rw [turn.1,Nat.add_assoc,Nat.mul_assoc]
      simpa only [List.take_succ_cons,gains,load,List.map_cons,List.prod_cons,List.sum_cons] using lim
    obtain ⟨w,r⟩ := ih vv sub
    exact ⟨w,.step vv turn r⟩

theorem Free.regular (r : Free b u es v) (p : Bool)
    (h : ∀ i : Nat, es[i]? ≠ some .land) : Line b (tile p) u es v := by
  induction r with
  | nil => exact .nil _
  | @step u x v e es valid turn _ ih =>
    have ne : e ≠ .land := fun a => h 0 (by simp [a])
    exact .cons ⟨valid,turn,fun a => False.elim (ne a),by simp [tile]⟩
      (ih (fun i => h (i+1)))

theorem Free.mark (r : Free b u es v)
    (h : ∀ i j : Nat, es[i]? = some .land → es[j]? = some .land → i=j) :
    ∃ p, Line b (tile p) u es v := by
  induction r with
  | nil => exact ⟨true,.nil _⟩
  | @step u x v e es valid turn rest ih =>
    by_cases a : e=.land
    · have tail : ∀ i : Nat, es[i]? ≠ some .land := by
        intro i bad
        have := h 0 (i+1) (by simp [a]) bad
        omega
      by_cases good : reflect x
      · exact ⟨true,.cons ⟨valid,turn,by simp [tile,good],by simp [tile]⟩
          (rest.regular true tail)⟩
      · exact ⟨false,.cons ⟨valid,turn,by simp [tile,good],by simp [tile]⟩
          (rest.regular false tail)⟩
    · obtain ⟨p,q⟩ := ih (fun i j l r => Nat.succ.inj (h (i+1) (j+1) l r))
      exact ⟨p,.cons ⟨valid,turn,fun f => False.elim (a f),by simp [tile]⟩ q⟩

theorem wide_space (hb : 31≤b) (hl : b+1=2^L) (hL : 5≤L) (hx : legal b u) :
    Space b (wrap 8 u) (plan L) := by
  intro t ht
  rw [plan_len hL] at ht
  have cap := capacity hb hl hL (show t≤8*L by omega)
  have lo := start_mass (by omega) hx 8
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lo (load_pos _ _))
  rw [wrap_len,Nat.mul_comm 2, Nat.mul_assoc]
  rw [show 8+u.length+8+gains (plan L) t = u.length+8+(8+gains (plan L) t) by omega,
      Nat.pow_add b (u.length+8)]
  exact Nat.mul_le_mul_left _ cap

theorem wrap_valid (hb : 1<b) (hx : legal b u) (k : Nat) : legal b (wrap k u) := by
  simpa [fill] using legal_fill (u:=[]) hb (by simp [legal]) hx 0 k

theorem arbitrary (hb : 31≤b) (hl : b+1=2^L) (hL : 5≤L) (hx : legal b u) :
    ∃ (p : Bool) (v : Row), Line b (tile p) (wrap 8 u) (plan L) v := by
  obtain ⟨v,f⟩ := free_run (by omega) (wrap_valid (by omega) hx _) (wide_space hb hl hL hx)
  obtain ⟨p,h⟩ := f.mark (by
    intro i j a b
    rw [plan_land hL] at a b
    omega)
  exact ⟨p,v,h⟩

end ScaleDigits
