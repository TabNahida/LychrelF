import CodedLychrel

/-!
Closed walks on paired digits, with an independently growing run in the
centre. The lengths of the two walks need not agree. All positions use
ordinary base-b digits, including the leading-digit test.
-/

namespace ReturnCode
open Coded

variable {b : Nat}

-- Two evaluations determine a function of the form A*b^k+B.
private def Aff (b : Nat) (f : Nat → Nat) : Prop :=
  ∀ k, f (k+1) + b * f 0 = b * f k + f 1

private theorem determined {f h : Nat → Nat} (hf : Aff b f) (hh : Aff b h)
    (h0 : f 0 = h 0) (h1 : f 1 = h 1) (k : Nat) : f k = h k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have eq := hf k
    rw [h0,h1,ih,← hh k] at eq
    exact Nat.add_right_cancel eq

private theorem constant (n : Nat) : Aff b (fun _ => n) := by
  intro k
  exact Nat.add_comm _ _

private theorem plus {f h : Nat → Nat} (hf : Aff b f) (hh : Aff b h) :
    Aff b (fun k => f k + h k) := by
  intro k
  simp only [Nat.mul_add]
  have := hf k
  have := hh k
  omega

private theorem times {f : Nat → Nat} (hf : Aff b f) (n : Nat) :
    Aff b (fun k => f k * n) := by
  intro k
  simp only [← Nat.mul_assoc, ← Nat.add_mul, hf k]

private theorem rep (d : Fin b) : Aff b (fun k => value (List.replicate k d)) := by
  intro k
  change value (List.replicate (k+1) d) + b * value [] =
    b * value (List.replicate k d) + value [d]
  have e : List.replicate (k+1) d = List.replicate k d ++ [d] := by
    rw [← List.replicate_one, List.replicate_append_replicate]
  rw [e,value_append,show value ([] : Word b) = 0 by rfl]
  simp [Nat.mul_comm]

private theorem power (c : Nat) : Aff b (fun k => b ^ (k+c)) := by
  intro k
  dsimp only
  rw [Nat.add_right_comm k, Nat.pow_succ, Nat.zero_add, Nat.add_comm 1, Nat.pow_succ]
  simp only [Nat.mul_comm b]

private theorem sandwich (x y : Word b) (d : Fin b) :
    Aff b (fun k => value (x ++ (List.replicate k d ++ y))) := by
  simp only [value_append, List.length_append, List.length_replicate, Nat.mul_comm (value x)]
  exact plus (times (power y.length) (value x)) (plus (times (rep d) _) (constant _))

structure Frame (b : Nat) where
  outer : Pair b
  zero : Pair b
  one : Pair b
  inner : Pair b
  digit : Fin b
  gain : Nat
  u : Nat
  v : Nat
  f : Nat

def Frame.phase (a : Frame b) (k : Nat) : Phase b :=
  ⟨a.outer, a.inner.wrap (List.replicate k a.digit),
    fun s => if s = 0 then a.zero else a.one, b ^ a.gain, a.u, a.v, a.f, 0, false⟩

def Link (a c : Frame b) : Prop :=
  Valid (a.phase 0) (c.phase a.gain) ∧
  Fits (a.phase 1) (c.phase (1+a.gain)) (a.phase 1).core (c.phase (1+a.gain)).core

instance (a c : Frame b) : Decidable (Link a c) := by
  unfold Link Fits
  infer_instance

private theorem powCore (a : Frame b) (e : Nat) :
    Aff b (fun k => b ^ (a.phase (k+e)).core.length) := by
  simp only [Frame.phase, Pair.wrap, List.length_append, List.length_replicate]
  simp only [Nat.add_comm a.inner.l.length]
  simpa only [Nat.add_assoc] using (power (b := b) (e + a.inner.r.length + a.inner.l.length))

private theorem affCore (a : Frame b) (e : Nat) :
    Aff b (fun k => value (a.phase (k+e)).core) := by
  simp only [Frame.phase, Pair.wrap, ← List.replicate_append_replicate, List.append_assoc]
  exact sandwich _ _ _

private theorem affSum (a : Frame b) :
    Aff b (fun k => mirrorSum (a.phase k).core) := by
  apply plus (affCore a 0)
  simp only [Frame.phase,Pair.wrap,List.reverse_append,List.reverse_replicate,List.append_assoc]
  exact sandwich _ _ _

theorem valid {a c : Frame b} (ok : Link a c) (k : Nat) :
    Valid (a.phase k) (c.phase (k+a.gain)) := by
  refine ⟨⟨?_,?_⟩,ok.1.2⟩
  · exact determined (times (powCore a 0) (b ^ a.gain))
      (times (powCore c a.gain) 1) (by simp only [Nat.zero_add]; exact ok.1.1.1) ok.2.1 k
  · have l : Aff b (fun k => mirrorSum (a.phase k).core +
        a.u * b ^ (a.phase k).core.length + a.v) := by
      simp only [Nat.mul_comm a.u]
      exact plus (plus (affSum a) (times (powCore a 0) _)) (constant _)
    have r : Aff b (fun k => value (c.phase (k+a.gain)).core * 1 +
        a.f * b ^ (a.phase k).core.length + 0) := by
      simp only [Nat.mul_comm a.f]
      exact plus (plus (times (affCore c a.gain) _) (times (powCore a 0) _)) (constant _)
    exact determined l r (by simp only [Nat.zero_add]; exact ok.1.1.2) ok.2.2 k

abbrev Bits := List Bool

def letters (w : Bits) : Code := w.map (fun t => if t then 1 else 0)

def Frame.block (a : Frame b) (t : Bool) := if t then a.one else a.zero

def Frame.num (a : Frame b) (k : Nat) (w : Bits) : Nat :=
  value ((a.phase k).word (letters w))

-- Neither argument is a prefix of the other.
def Apart (x y : Word b) : Prop :=
  x.take (min x.length y.length) ≠ y.take (min x.length y.length)

instance (x y : Word b) : Decidable (Apart x y) := by unfold Apart; infer_instance

def Readable (a : Frame b) : Prop :=
  (∀ t, Apart a.inner.l (a.block t).l) ∧
  (∀ t u, t ≠ u → Apart (a.block t).l (a.block u).l)

instance (a : Frame b) : Decidable (Readable a) := by unfold Readable; infer_instance

private theorem noMatch {x y : Word b} (h : Apart x y) (u v : Word b) :
    x ++ u ≠ y ++ v := by
  intro eq
  have he := congrArg (List.take (min x.length y.length)) eq
  rw [List.take_append_of_le_length (Nat.min_le_left ..),
      List.take_append_of_le_length (Nat.min_le_right ..)] at he
  exact h he

private theorem unwrap {p : Pair b} {x y : Word b} (h : p.wrap x = p.wrap y) : x = y :=
  List.append_cancel_right (List.append_cancel_left h)

private theorem read {a : Frame b} (h : Readable a) {k l : Nat} {x y : Bits}
    (eq : (a.phase k).middle (letters x) = (a.phase l).middle (letters y)) :
    x = y ∧ k = l := by
  have recStep (i : Nat) (t : Bool) (w : Bits) :
      (a.phase i).middle (letters (t :: w)) =
      (a.block t).wrap ((a.phase i).middle (letters w)) := by cases t <;> rfl
  have empty (i : Nat) : (a.phase i).middle (letters []) =
      a.inner.wrap (List.replicate i a.digit) := rfl
  induction x generalizing y with
  | nil =>
    rw [empty] at eq
    cases y with
    | nil =>
      rw [empty] at eq
      exact ⟨rfl, by simpa using congrArg List.length (unwrap eq)⟩
    | cons t y =>
      rw [recStep] at eq
      exact (noMatch (h.1 t) _ _ eq).elim
  | cons t x ih =>
    rw [recStep] at eq
    cases y with
    | nil =>
      rw [empty] at eq
      exact (noMatch (h.1 t) _ _ eq.symm).elim
    | cons u y =>
      rw [recStep] at eq
      have same : t = u := by
        apply Classical.byContradiction; intro ne
        exact noMatch (h.2 t u ne) _ _ eq
      subst u
      obtain ⟨e,hk⟩ := ih (unwrap eq)
      exact ⟨congrArg (t :: ·) e, hk⟩

variable {p : Nat} [NeZero p]

def after (a : Fin p → Frame b) : Nat → Fin p × Nat
  | 0 => (0,0)
  | t+1 =>
    let (i,s) := after a t
    (i+1,s+(a i).gain)

def Cycle (a : Fin p → Frame b) (g : Nat) : Prop :=
  (∀ i, Link (a i) (a (i+1))) ∧ after a p = (0,g) ∧ Readable (a 0) ∧
  (∀ i : Fin p, i.val ≠ 0 → Apart (a 0).outer.l (a (after a i.val).1).outer.l)

instance (a : Fin p → Frame b) (g : Nat) : Decidable (Cycle a g) := by
  unfold Cycle
  infer_instance

variable {a : Fin p → Frame b} {g : Nat}

theorem advance (hb : 1 < b) (ok : Cycle a g) (x : Bits) (k t : Nat) :
    iterate hb ((a 0).num k x) t =
    (a (after a t).1).num (k+(after a t).2) x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_sum,ih,iterate,iterate,Frame.num,
        add_word hb (valid (ok.1 _) _)]
    simp only [Frame.num,after, Nat.add_assoc]
    rfl

theorem avoids (hb : 1 < b) (ok : Cycle a g) (x : Bits) (k : Nat) :
    Lychrel hb ((a 0).num k x) := by
  refine ⟨(word_safe hb (valid (ok.1 0) k) (letters x)).1, ?_⟩
  intro t
  rw [advance hb ok]
  exact (word_safe hb (valid (ok.1 _) _) _).2

theorem cycle_step (hb : 1 < b) (ok : Cycle a g) (x : Bits) (k : Nat) :
    iterate hb ((a 0).num k x) p = (a 0).num (k+g) x := by
  rw [advance hb ok,ok.2.1]

theorem many (hb : 1 < b) (ok : Cycle a g) (x : Bits) (k m : Nat) :
    iterate hb ((a 0).num k x) (p*m) = (a 0).num (k+g*m) x := by
  induction m with
  | zero => simp [iterate]
  | succ m ih => rw [Nat.mul_succ,iterate_sum,ih,cycle_step hb ok,Nat.mul_succ,Nat.add_assoc]

theorem merged (hb : 1 < b) (ok : Cycle a g) {x y : Bits} {k l : Nat}
    (meet : Merge hb ((a 0).num k x) ((a 0).num l y)) :
    x = y ∧ k % g = l % g := by
  obtain ⟨u,v,e⟩ := meet
  have pos := Nat.pos_of_ne_zero (NeZero.ne p)
  have le : u ≤ p*u := by simpa using Nat.mul_le_mul_right u pos
  let r := p*u-u
  let m := (v+r)/p
  let i : Fin p := ⟨(v+r)%p,Nat.mod_lt _ pos⟩
  have eq := congrArg (fun z => iterate hb z r) e
  change iterate hb (iterate hb _ _) _ = iterate hb (iterate hb _ _) _ at eq
  rw [← iterate_sum, ← iterate_sum, show u+r = p*u by unfold r; omega,
      show v+r = p*m + i.val from (Nat.div_add_mod _ _).symm, iterate_sum hb _ (p*m),
      many hb ok, many hb ok, advance hb ok] at eq
  have same := same_word hb (valid (ok.1 0) (k+g*u))
    (valid (ok.1 (after a i.val).1) (l+g*m+(after a i.val).2)) (x := letters x) (y := letters y) eq
  have zero : i.val = 0 := by
    apply Classical.byContradiction; intro ne
    exact noMatch (ok.2.2.2 i ne) _ _ same
  rw [zero,after] at same
  have dec := read ok.2.2.1 (x := x) (y := y) (k := k+g*u) (l := l+g*m) (unwrap same)
  exact ⟨dec.1, by simpa using congrArg (· % g) dec.2⟩

theorem exact_merge (hb : 1 < b) (ok : Cycle a g) (x y : Bits) (k l : Nat) :
    Merge hb ((a 0).num k x) ((a 0).num l y) ↔ x = y ∧ k % g = l % g := by
  refine ⟨merged hb ok, ?_⟩
  rintro ⟨rfl,h⟩
  refine ⟨p*(l/g),p*(k/g),?_⟩
  rw [many hb ok,many hb ok]
  have : k+g*(l/g) = l+g*(k/g) := by
    have ek := Nat.div_add_mod k g
    have el := Nat.div_add_mod l g
    omega
  rw [this]

-- Accommodate unequal block widths by absorbing unused space in the run.
def size (z : Pair b) : Nat := z.l.length + z.r.length

def width (q : Frame b) := size q.outer + size q.inner

def stride (q : Frame b) := max (size q.zero) (size q.one)

def padding (q : Frame b) : Bits → Nat
  | [] => 0
  | t :: w => stride q - size (q.block t) + padding q w

private theorem middle_size (q : Frame b) (w : Bits) (k : Nat) :
    ((q.phase (padding q w+k)).middle (letters w)).length =
    size q.inner + stride q * w.length + k := by
  induction w generalizing k with
  | nil => simp [padding,letters,Phase.middle,Frame.phase,Pair.wrap,size]; omega
  | cons t w ih =>
    have step (s : Nat) : (q.phase s).middle (letters (t :: w)) =
        (q.block t).wrap ((q.phase s).middle (letters w)) := by cases t <;> rfl
    have le : size (q.block t) ≤ stride q := by
      cases t
      · exact Nat.le_max_left ..
      · exact Nat.le_max_right ..
    rw [step,padding,show stride q - size (q.block t) + padding q w + k =
        padding q w + (stride q - size (q.block t) + k) by omega, Pair.wrap,
        List.length_append,List.length_append,ih,List.length_cons,Nat.mul_succ]
    unfold size at *
    omega

theorem length_num (hb : 1 < b) (ok : Cycle a g) (x : Bits) (k : Nat) :
    (digits hb ((a 0).num (padding (a 0) x+k) x)).length =
    width (a 0) + stride (a 0) * x.length + k := by
  have leadEnd := (valid (ok.1 0) (padding (a 0) x+k)).2.2.2.2.2.1
  have pos : 0 < lead (((a 0).phase (padding (a 0) x+k)).word (letters x)) :=
    lead_append _ _ leadEnd
  rw [Frame.num, (correct hb _ pos).2, List.length_reverse,
      Phase.word,Pair.wrap,List.length_append,List.length_append,middle_size]
  simp only [width,size,Frame.phase]
  omega

private def binary : (m : Nat) → Nat → Bits
  | 0, _ => []
  | m+1, i => decide (i % 2 = 1) :: binary m (i/2)

private theorem binaryLen (m i : Nat) : (binary m i).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [binary,List.length_cons,ih]

private theorem binaryInj (m i j : Nat) (hi : i < 2^m) (hj : j < 2^m)
    (h : binary m i = binary m j) : i = j := by
  induction m generalizing i j with
  | zero => simp at hi hj; omega
  | succ m ih =>
    rw [Nat.pow_succ] at hi hj
    rw [binary,binary,List.cons.injEq] at h
    have eq := ih (i/2) (j/2) (by omega) (by omega) h.2
    have parity : i % 2 = 1 ↔ j % 2 = 1 := by
      constructor
      · intro e; exact of_decide_eq_true (h.1 ▸ decide_eq_true e)
      · intro e; exact of_decide_eq_true (h.1.symm ▸ decide_eq_true e)
    omega

/-- A different trajectory for each index, at every indicated width. -/
def Count (hb : 1 < b) (n h : Nat) : Prop :=
  ∀ m k : Nat, ∃ f : Fin (2^m) → Nat,
    (∀ i, Lychrel hb (f i) ∧ (digits hb (f i)).length = n+h*m+k) ∧
    (∀ i j, Merge hb (f i) (f j) → i = j)

theorem count (hb : 1 < b) (ok : Cycle a g) : Count hb (width (a 0)) (stride (a 0)) := by
  intro m k
  refine ⟨fun i => (a 0).num (padding (a 0) (binary m i.val)+k) (binary m i.val), ?_, ?_⟩
  · intro i
    exact ⟨avoids hb ok _ _, by rw [length_num hb ok, binaryLen]⟩
  · intro i j e
    exact Fin.ext (binaryInj m _ _ i.isLt j.isLt (merged hb ok e).1)

#print axioms ReturnCode.count
#print axioms ReturnCode.exact_merge
end ReturnCode
