import CopyPattern

/-!
A genuine integer can realize an arbitrary finite part of either array.
No phase has three consecutive nines, so the carry on the high side is
forced by three available sums. The low carry is propagated from zero.
-/
namespace Guard.Budget.Pattern
open Middle (width low high pair upper lower next)
variable {s : Bool} {i n o d j : Nat}

def Fits (s : Bool) (i n o d : Nat) : Prop :=
  ∀ j, j < d → pair ten n (o+j) = q s i j

theorem hBit (s : Bool) (i j : Nat) : h s i j < 2 := by unfold h; omega

theorem force {a b c : Nat} (ha : a < 19) (p : b < 2) (r : c < 2) (same : a ≠ 9 ∨ b = c) :
    (a+b)/10 = (a+c)/10 := by omega

theorem Fits.one (m : Fits s i n o (d+3)) (p : 0 < n)
    (lt : j < d+3) (known : q s i j ≠ 9 ∨ upper ten n (o+(j+1)) = h s i (j+1)) :
    upper ten n (o+j) = h s i j := by
  rw [(highEq n (o+j) p).1,m j lt,(atCell s i j).2.2.1]
  exact force (atCell s i j).1 (hiBound n _) (hBit s i _) known

theorem Fits.highBit (m : Fits s i n o (d+3)) (p : 0 < n) (lt : j ≤ d) :
    upper ten n (o+j) = h s i j := by
  rcases (atCell s i j).2.2.2.1 with a|b|c
  · exact m.one p (by omega) (Or.inl a)
  · exact m.one p (by omega) (Or.inr (m.one p (by omega) (Or.inl b)))
  exact m.one p (by omega) (Or.inr (m.one p (by omega)
    (Or.inr (m.one p (by omega) (Or.inl c)))))

theorem Fits.lowBit (m : Fits s i n o (d+3)) (z : lower ten n o = 0) (lt : j ≤ d) :
    lower ten n (o+j) = l s i j := by
  induction j with
  | zero => exact z.trans (initial s i).1.symm
  | succ j ih =>
    rw [← Nat.add_assoc, (lowEq n (o+j)).1, m j (by omega), ih (by omega)]
    exact (atCell s i j).2.1.symm

theorem Fits.lowDigit (m : Fits s i n o (d+3)) (z : lower ten n o = 0) (lt : j < d) :
    low ten (next 10 n) (o+j) = x s i j := by
  rw [(lowEq n _).2,m j (by omega),m.lowBit z (by omega)]
  rfl

theorem Fits.highDigit (m : Fits s i n o (d+3)) (p : 0 < n) (lt : j < d) :
    high ten (next 10 n) (o+j+upper ten n 0) = y s i j := by
  rw [(highEq n _ p).2,m j (by omega),Nat.add_assoc,m.highBit p (by omega)]
  rfl

theorem Fits.nextRow {v : Nat} (m : Fits s i n o (d+3)) (p : 0 < n)
    (z : lower ten n o = 0) (e : upper ten n 0 = growth i)
    (index : v+extra s i = o)
    (left : used s i = 1 → high ten (next 10 n) v = h s i 0)
    (right : extra s i = 1 → low ten (next 10 n) v = 0) :
    Fits s (i+1) (next 10 n) v d := by
  have plus : extra s i ≤ 1 := by unfold extra; split <;> omega
  have gain : used s i ≤ 1 := by
    cases s with
    | true => exact stepCost i
    | false => simp [used,extra,growth];omega
  have eq : used s i = growth i + extra s i := rfl
  intro j lt
  unfold pair
  cases j with
  | zero =>
    rw [Nat.add_zero,(initial s i).2.2]
    congr 1
    · split
      · exact right (by assumption)
      · rw [show v = o by omega]
        exact m.lowDigit z lt
    · split
      · exact left (by assumption)
      · rw [show v = o+0+upper ten n 0 by omega]
        exact m.highDigit (j:=0) p lt
  | succ j =>
    rw [(atCell s i j).2.2.2.2]
    congr 1
    · split
      · rw [show v+j.succ = o+j by omega]
        exact m.lowDigit z (by omega)
      · rw [show v+j.succ = o+(j+1) by omega]
        exact m.lowDigit z lt
    · split
      · rw [show v+j.succ = o+j+upper ten n 0 by omega]
        exact m.highDigit p (by omega)
      · rw [show v+j.succ = o+(j+1)+upper ten n 0 by omega]
        exact m.highDigit p lt

theorem Fits.refGain (m : Fits false i n 0 (d+3)) (pos : 0 < n) :
    upper ten n 0 = growth i := by
  have a : h false i 0 = growth i := (initial false i).2.1
  exact (m.highBit (j:=0) pos (by omega)).trans a

theorem Fits.refStep (m : Fits false i n 0 (d+3)) (pos : 0 < n) :
    Fits false (i+1) (next 10 n) 0 d := by
  have a := m.refGain pos
  refine m.nextRow pos rfl a rfl (fun z => ?_) (fun z => ?_)
  · have u : growth i = 1 := by simpa [extra,used] using z
    rw [(Middle.grows ten n pos).2 (a.trans u)]
    exact (m.highBit (j:=0) pos (by omega)).symm.trans (a.trans u) |>.symm
  · simp [extra] at z

#print axioms Fits.refStep
end Guard.Budget.Pattern
