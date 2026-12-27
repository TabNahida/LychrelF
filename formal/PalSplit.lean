import PalChain

/-! Split a run at its first increase of width. -/
namespace PalSteps
open Middle Ordinary
set_option maxHeartbeats 2500000
variable {b x y i n j k t : Nat} {hb : 1<b}

theorem scaled.bitEq (s : scaled hb x j) (i : Nat) :
    bit (low hb (orbit b x j) i)=bit (low hb x i) := by
  rw [s i]
  simp [bit,Nat.mul_eq_zero]

theorem scaled.after (s : scaled hb x j) (l : Alive b (orbit b x j))
    (m : Mask hb (orbit b x j)) : overlap hb x (orbit b x (j+1)) := by
  obtain ⟨z,h⟩ := overlap_of_mask l m
  exact ⟨z,fun i => (h i).trans (by rw [s.bitEq,s.bitEq])⟩

theorem subdivision (base : 2<b) (h : Chain b x n) (hb : 1<b) :
    scaled hb x n ∨ ∃ j k, n=j+1+k ∧
      2^(j+1)*low hb x 0=b+1 ∧ mono hb x (low hb x 0) ∧
      overlap hb x (orbit b x (j+1)) ∧ Chain b (orbit b x (j+1)) k := by
  induction n with
  | zero =>
    left;intro i;rw [Nat.pow_zero,Nat.one_mul];rfl
  | succ n ih =>
    have a := h.cut (j:=n) (by omega)
    rcases ih a with r|⟨j,k,e,z,m,w,_⟩
    · rcases (landing (hb:=hb) base a.out.1).mp h.out.2 with q|q
      · left
        intro i
        change low hb (next b (orbit b x n)) i=_
        rw [quietDigits a.out q,r,Nat.pow_succ',Nat.mul_assoc]
      right
      have sums (i : Nat) : low hb x i=0 ∨ 2^(n+1)*low hb x i=b+1 := by
        by_cases l : i<width hb (orbit b x n)
        · have u := q _ l
          rw [a.out.row hb,r,←Nat.mul_assoc,←Nat.pow_succ'] at u
          rcases u with u|u
          · left;exact (Nat.mul_eq_zero.mp u).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
          exact .inr u
        have e := blank hb (Nat.le_of_not_gt l)
        rw [r] at e
        left;exact (Nat.mul_eq_zero.mp e).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
      have f := (sums 0).resolve_left (Nat.ne_of_gt (h.head.lead hb))
      refine ⟨n,0,rfl,f,?_,r.after a.out q,h.part (by omega)⟩
      intro i
      rcases sums i with v|v
      · exact .inl v
      right;exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (v.trans f.symm)
    exact .inr ⟨j,k+1,by omega,z,m,w,h.part (by omega)⟩

theorem makeJump (p : Alive b x) (u : mono hb x t) (eq : 2^(j+1)*t=b+1) :
    Chain b x (j+1) ∧ overlap hb x (orbit b x (j+1)) := by
  rw [Nat.pow_succ',Nat.mul_assoc] at eq
  have f : fits hb x j := by
    intro i
    rcases u i with v|v
    · rw [v,Nat.mul_zero];omega
    rw [v];omega
  obtain ⟨c,s⟩ := fitSteps p f
  have m : Mask hb (orbit b x j) := by
    intro i _
    rw [c.out.row hb,s]
    rcases u i with v|v
    · simp [v]
    rw [v];exact .inr eq
  exact ⟨c.more (maskOK c.out.1 m).2,s.after c.out m⟩

theorem overlap.one (v : overlap hb x y) (l : Alive b x) : 1≤low hb y 1 := by
  have a := l.lead hb
  rw [v.2 0]
  unfold bit
  rw [ite_eq_right (Nat.ne_of_gt a)]
  omega

theorem overlap.two (v : overlap hb x y) (i : Nat) : low hb y i≤2 := by
  cases i with
  | zero => rw [v.1];omega
  | succ i => rw [v.2];unfold bit;split <;> split <;> omega

theorem overlap.bits (v : overlap hb x y) : mono hb y 1 ↔ sparse hb x := by
  constructor
  · intro h i
    have e := h (i+1)
    rw [v.2] at e
    unfold bit at e;split at e <;> split at e <;> omega
  · intro h i
    cases i with
    | zero => exact .inr v.1
    | succ i =>
      rw [v.2]
      have z := h i
      unfold bit;split <;> split <;> omega

theorem overlap.thick (v : overlap hb x y) (l : Alive b x) : ¬sparse hb y := by
  intro h
  have a := v.1
  exact (h 0).elim (by omega) (Nat.ne_of_gt (v.one l))

end PalSteps
