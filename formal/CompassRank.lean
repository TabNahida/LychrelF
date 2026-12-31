import CompassCheck

namespace DecimalRead.Compass
open Guard.Budget (ten qBound)
open Middle (pair)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {s t x i j k q r u m e n y : Nat}

theorem node (hs : s < 815) : col s < 5 ∧ lower s ≤ upper s ∧ upper s ≤ 80 := by
  have z := extract audited hs
  simp only [audit,valid,Bool.and_eq_true,decide_eq_true_eq] at z
  exact ⟨z.1.1.1.2,z.1.1.2,z.1.2⟩

theorem read_ok (hs : s < 815) (hq : q < 19) :
    (if read s q < 128 then
      lower s ≤ read s q ∧ read s q ≤ upper s ∧
        (read s q ≠ 18 ∨ 2 ≤ col s ∧ identify (digit s q) = name s)
    else
      let a := read s q - 128
      a < 815 ∧ col a = col s + 1 ∧ prefixAt a = digit s q ∧
      name a = name s ∧ lower s ≤ lower a ∧ upper a ≤ upper s) := by
  have good := extract audited hs
  simp only [audit,Bool.and_eq_true] at good
  have z := extract good.2 hq
  simp only [Bool.and_eq_true] at z
  have h := z.1.1
  unfold inside at h
  split <;> rename_i b
  · simpa only [b, ite_true, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      beq_iff_eq,bne_iff_ne,and_assoc] using h
  simpa only [b,ite_false,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using h

theorem use_gate (hs : s < 815) (hr : r < 19) (h : linked s t u = true)
    (hu : u < 28) (hu' : e < 28)
    (z : Back.edge (Back.moves u r) (Back.entry q e)) :
    ceilOf (read s q) < floorOf (read t r) ∨
    (read s q = 18 ∧ read t r = 18) ∨
    (128 ≤ read s q ∧ 128 ≤ read t r ∧
        linked (read s q-128) (read t r-128) e = true) := by
  have good := extract audited hs
  simp only [audit,Bool.and_eq_true] at good
  have a := extract good.2 hr
  have d : along s r (code t u) = true := by
    simp only [Bool.and_eq_true] at a
    simp only [linked,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · rw [← h]; exact a.1.2
    rw [← h]; exact a.2
  have nz : code t u ≠ 0 := by unfold code; omega
  have nz' : Back.entry q e ≠ 0 := by unfold Back.entry; omega
  have cu : code t u%32 = u := by unfold code; omega
  have ct : code t u/32 - 1 = t := by unfold code; omega
  have ce : Back.entry q e%32 = e := by unfold Back.entry; omega
  have cq : Back.entry q e/32-1 = q := by unfold Back.entry; omega
  simp only [along,cu,ct,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at d
  have f := d.resolve_left nz
  have g : lift s t r (Back.entry q e) = true := by
    rcases z with z|z
    · rw [← z]; exact f.1
    rw [← z]; exact f.2
  simpa only [lift,cq,ce,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    nz',false_or,or_assoc,and_assoc] using g

def score : Nat → Nat → Nat → Nat
  | 0, s, _ => lower s
  | n+1, s, x =>
    let v := read s (pair ten x (col s))
    if v < 128 then v else score n (v-128) x

theorem limits (hs : s < 815) (n x : Nat) :
    lower s ≤ score n s x ∧ score n s x ≤ upper s := by
  induction n generalizing s with
  | zero => exact ⟨Nat.le_refl _,(node hs).2.1⟩
  | succ n ih =>
    have a := read_ok hs (qBound x (col s))
    rw [score]
    split <;> rename_i b
    · rw [ite_eq_left b] at a
      exact ⟨a.1,a.2.1⟩
    rw [ite_eq_right b] at a
    have v := ih a.1
    exact ⟨Nat.le_trans a.2.2.2.2.1 v.1,Nat.le_trans v.2 a.2.2.2.2.2⟩

theorem between (hs : s < 815) (n x : Nat) :
    let a := read s (pair ten x (col s))
    floorOf a ≤ score (n+1) s x ∧ score (n+1) s x ≤ ceilOf a := by
  have d := read_ok hs (qBound x (col s))
  dsimp only [score,floorOf,ceilOf]
  split <;> rename_i b
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  rw [ite_eq_right b] at d
  exact limits d.1 n x

/-- No predecessor or successor hypothesis on the integer is needed here. -/
theorem advance_score (hx : 0 < x) (hs : s < 815) (ht : t < 815)
    (d : col s = col t) (z : linked s t (Back.gate x (col s)) = true)
    (room : 5 ≤ n+col s) :
    score n s x < score n t (T x) ∨ score n s x = 18 ∧ score n t (T x) = 18 := by
  induction n generalizing s t with
  | zero => have := (node hs).1; omega
  | succ n ih =>
    have f := use_gate hs (qBound (T x) (col s)) z (Back.label hx _).2
      (Back.label hx _).2 (Back.real hx (col s))
    let a := read s (pair ten x (col s))
    let b := read t (pair ten (T x) (col t))
    have g : ceilOf a < floorOf b ∨ a = 18 ∧ b = 18 ∨
        128 ≤ a ∧ 128 ≤ b ∧ linked (a-128) (b-128) (Back.gate x (col s+1)) = true := by
      unfold a b
      rw [←d]
      exact f
    rcases g with u | ⟨v,w⟩ | ⟨v,w,p⟩
    · exact .inl (Nat.lt_of_le_of_lt (between hs n x).2
        (Nat.lt_of_lt_of_le u (between ht n (T x)).1))
    · unfold a at v
      unfold b at w
      right
      simp only [score,v,w,show 18 < 128 by decide,ite_true,and_self]
    · have c := read_ok hs (qBound x (col s))
      have e := read_ok ht (qBound (T x) (col t))
      rw [ite_eq_right (Nat.not_lt.mpr v)] at c
      rw [ite_eq_right (Nat.not_lt.mpr w)] at e
      have h : col (a-128) = col (b-128) := by rw [c.2.1,e.2.1,d]
      have goal := ih c.1 e.1 h (by rw [c.2.1]; exact p)
        (by rw [c.2.1]; omega)
      unfold a at v
      unfold b at w
      simp only [score,ite_eq_right (Nat.not_lt.mpr v),ite_eq_right (Nat.not_lt.mpr w)]
      exact goal

def triple (x : Nat) := 19*(19*A x+B x)+C x
def partialKey (x : Nat) : Nat → Nat
  | 0 => 0
  | 1 => A x
  | 2 => 19*A x+B x
  | _+3 => triple x

theorem grow_key (ok : prefixAt s = partialKey x (col s)) :
    digit s (pair ten x (col s)) = partialKey x (col s+1) := by
  unfold digit
  rw [ok]
  generalize col s = n
  match n with
  | 0 => simp [partialKey,A]
  | 1 => rfl
  | 2 => rfl
  | n+3 => exact ite_eq_right (by omega)

theorem decoded (hs : s < 815) (key : prefixAt s = partialKey x (col s))
    (room : 5 ≤ n + col s) (h : score n s x = 18) : identify (triple x) = name s := by
  induction n generalizing s with
  | zero => have := (node hs).1; omega
  | succ n ih =>
    have a := read_ok hs (qBound x (col s))
    have j := grow_key key
    rw [score] at h
    split at h <;> rename_i b
    · rw [ite_eq_left b] at a
      obtain ⟨e,t⟩ := a.2.2.resolve_left (by omega)
      have w : partialKey x (col s+1) = triple x := by
        rw [show col s+1=col s-2+3 by omega]
        rfl
      rwa [j,w] at t
    rw [ite_eq_right b] at a
    have f := ih a.1 (by rw [a.2.1,a.2.2.1,j]) (by rw [a.2.1]; omega) h
    rw [a.2.2.2.1] at f
    exact f

end DecimalRead.Compass
