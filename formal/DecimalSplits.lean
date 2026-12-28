import DecimalSupply

/-!
Force two digit differences outside 0, 1 and 9. The first excludes a
palindrome and an equal-width parent, the other excludes a parent one
digit shorter. Split all other active pairs independently.
-/
namespace DecimalRoots
open ColumnTape (num)
variable {x p i u : Nat} {a : Nat → Nat}

def Apart (a b : Nat) :=
  (a+2 ≤ b ∧ b ≤ a+8) ∨ (b+2 ≤ a ∧ a ≤ b+8)

def Root (y : Nat) :=
  0 < y ∧ Ordinary.rev 10 y ≠ y ∧ ∀ z, 0 < z → T z ≠ y

theorem forbidden {z i : Nat} (v : i < W z) :
    ¬ Apart (H (T z) (i+E z)) (L (T z) i) := by
  have := lo z i
  have := hi z i v
  have := lb z i
  have := lb z (i+1)
  have := ub z i
  have := ub z (i+1)
  unfold Apart
  omega

theorem flip {y j : Nat} (v : j < W y) :
    H y j = L y (W y-1-j) :=
  Middle.reflected _ v

theorem mirror (v : i < W x) : Q x (W x-1-i) = Q x i := by
  rw [total,total,flip (by omega),flip v,show W x-1-(W x-1-i)=i by omega,Nat.add_comm]

theorem blocked (fit : 2*p+2 ≤ W x) (pos : 2 ≤ p)
    (same : Apart (H x p) (L x p)) (rise : Apart (H x p) (L x (p-1))) :
    Root x := by
  refine ⟨Middle.positive ten (by change 0 < W x; omega),?_,?_⟩
  · intro h
    have z := (Ordinary.palindrome ten x).mp h.symm
    have e : L x p = H x p := congrArg (fun w => Middle.atPos w p) z
    unfold Apart at same
    omega
  · intro y py hy
    have w := plus y py
    have e := eb y
    rw [hy] at w
    by_cases g : E y = 0
    · have h := forbidden (z:=y) (i:=p) (by omega)
      rw [hy,g,Nat.add_zero] at h
      exact h same
    · have h := forbidden (z:=y) (i:=p-1) (by omega)
      rw [hy,show p-1+E y=p by omega] at h
      exact h rise

def Split (x : Nat) (a : Nat → Nat) :=
  0 < a 0 ∧ ∀ i, 2*i+2 ≤ W x →
    a i < 10 ∧ a i ≤ Q x i ∧ Q x i ≤ a i+9

def out (x : Nat) (a : Nat → Nat) (j : Nat) :=
  if 2*j+2 ≤ W x then Q x j-a j
  else if 2*j+1 = W x then L x j
  else a (W x-1-j)

def number (x : Nat) (a : Nat → Nat) := num 10 (W x) (out x a)

theorem sides (v : 2*i+2 ≤ W x) :
    out x a i = Q x i-a i ∧ out x a (W x-1-i) = a i := by
  constructor
  · simp only [out,ite_eq_left v]
  · simp only [out,ite_eq_right (show ¬2*(W x-1-i)+2 ≤ W x by omega),
      ite_eq_right (show ¬2*(W x-1-i)+1 = W x by omega),
      show W x-1-(W x-1-i)=i by omega]

theorem intact (split : Split x a) (v : i < W x) :
    out x a i + out x a (W x-1-i) = Q x i := by
  have one (j : Nat) (w : 2*j+2 ≤ W x) :
      out x a j + out x a (W x-1-j) = Q x j := by
    rw [(sides w).1,(sides w).2]
    exact Nat.sub_add_cancel (split.2 j w).2.1
  by_cases w : 2*i+2 ≤ W x
  · exact one i w
  by_cases c : 2*i+1=W x
  · rw [total,flip v,show W x-1-i=i by omega]
    simp only [out,ite_eq_right w,ite_eq_left c]
  · have h := one (W x-1-i) (by omega)
    rw [mirror v,show W x-1-(W x-1-i)=i by omega,Nat.add_comm] at h
    exact h

theorem realize (size : 2 ≤ W x) (split : Split x a) :
    W (number x a) = W x ∧ T (number x a) = T x ∧
      ∀ i, 2*i+2 ≤ W x →
        L (number x a) i = Q x i - a i ∧ H (number x a) i = a i := by
  have d : ColumnTape.Legal 10 (W x) (out x a) := by
    intro j v
    unfold out
    split
    · have := split.2 j (by omega)
      omega
    · split
      · have := wl x j
        omega
      · exact (split.2 _ (by omega)).1
  have top : 0 < out x a (W x-1) := by
    have h := (sides (x:=x) (i:=0) (a:=a) (by omega)).2
    rw [Nat.sub_zero] at h
    rw [h]; exact split.1
  obtain ⟨w,vals⟩ := ColumnTape.exactDigits ten d top (by omega)
  change W (number x a) = W x at w
  refine ⟨w,?_,?_⟩
  · have cmp : num 10 (W x) (fun i => out x a i + ColumnTape.mirror (W x) (out x a) i) =
        num 10 (W x) (fun i => L x i + H x i) := ColumnTape.equal (fun _ v => intact split v)
    rw [ColumnTape.plus,ColumnTape.plus,ColumnTape.represent ten,ColumnTape.opposite ten] at cmp
    unfold T Middle.next number
    rw [ColumnTape.reverseNum ten d top (by omega)]
    exact cmp
  · intro j v
    rw [flip (by omega),w]
    change Middle.low ten _ j = _ ∧ Middle.low ten _ _ = _
    unfold number
    rw [vals j (by omega),vals _ (by omega)]
    exact sides v

def pick (q : Nat) := if q ≤ 7 then q else if q ≤ 12 then 7 else q-9
def edge (q : Nat) := if q ≤ 9 then q else q-9

theorem pin {q r : Nat} (m : MiddleSum q) (s : r ≤ 18) :
    Apart (pick q) (q-pick q) ∧ Apart (pick q) (r-edge r) := by
  unfold MiddleSum at m
  unfold Apart pick edge
  split <;> split <;> try omega
  all_goals split <;> omega

noncomputable def allocation (x p : Nat) (b : Nat → Prop) (i : Nat) : Nat := by
  classical
  exact if i = 0 then min 9 (Q x i) else if i = p then pick (Q x i)
    else if i+1 = p then edge (Q x i)
    else if b i then min 9 (Q x i) else Q x i-9

theorem valid (h : Pivot x p) (b : Nat → Prop) :
    Split x (allocation x p b) := by
  obtain ⟨u,v,m⟩ := h
  constructor
  · have hx : 0 < x := Middle.positive ten (by change 0 < W x; omega)
    have z : 0 < H x 0 := Middle.leading ten hx
    simp only [allocation,ite_true,total]
    omega
  · intro j _
    have := qb x j
    unfold allocation
    split
    · omega
    split
    · subst j
      unfold MiddleSum at m
      unfold pick
      split <;> try omega
      split <;> omega
    split
    · unfold edge
      split <;> omega
    split <;> omega

noncomputable def seed (x p : Nat) (b : Nat → Prop) :=
  number x (allocation x p b)

theorem roots (h : Pivot x p) (b : Nat → Prop) :
    W (seed x p b) = W x ∧ T (seed x p b) = T x ∧ Root (seed x p b) := by
  have ok := valid h b
  obtain ⟨u,v,m⟩ := h
  obtain ⟨w,t,cols⟩ := realize (by omega) ok
  have z := pin m (qb x (p-1))
  have a : allocation x p b p = pick (Q x p) := by
    simp only [allocation,ite_eq_right (show p≠0 by omega),ite_true]
  have a' : allocation x p b (p-1) = edge (Q x (p-1)) := by
    simp only [allocation,ite_eq_right (show p-1≠0 by omega),ite_eq_right (show p-1≠p by omega),
      ite_eq_left (show p-1+1=p by omega)]
  unfold seed
  refine ⟨w,t,blocked (p:=p) (by omega) u ?_ ?_⟩
  · rw [(cols p v).1,(cols p v).2,a]
    exact z.1
  · rw [(cols p v).2,(cols (p-1) (by omega)).1,a,a']
    exact z.2

theorem read (h : Pivot x p) (b : Nat → Prop)
    (s : Available x i) (i0 : i≠p) (i1 : i+1≠p) :
    H (seed x p b) i = min 9 (Q x i) ↔ b i := by
  obtain ⟨u,v,m⟩ := s
  obtain ⟨_,_,cols⟩ := realize (by omega) (valid h b)
  unfold seed
  rw [(cols i (by omega)).2]
  simp only [allocation,ite_eq_right (show i≠0 by omega),ite_eq_right i0,ite_eq_right i1]
  unfold Active at m
  split
  · rename_i y
    exact iff_of_true rfl y
  · rename_i y
    exact iff_of_false (by omega) y

#print axioms roots
#print axioms read
end DecimalRoots
