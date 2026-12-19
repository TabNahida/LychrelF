import Std

/-!
A kernel-checked construction of ordinary Lychrel numbers via paired words.
No Mathlib or external decision procedure is required.
-/
namespace Coded

variable {b : Nat}
abbrev Word (b : Nat) := List (Fin b)

/-- Least significant digit first, obtained by actual division. -/
def digits (hb : 1 < b) (n : Nat) : Word b :=
  if h : n = 0 then [] else
    ⟨n % b, Nat.mod_lt _ (by omega)⟩ :: digits hb (n / b)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hb

def fromLow : Word b → Nat
  | [] => 0
  | d :: ds => d.val + b * fromLow ds

/-- All literal words below are written most significant digit first. -/
def value (w : Word b) : Nat := fromLow w.reverse

def add (hb : 1 < b) (n : Nat) : Nat := n + value (digits hb n)

def iterate (hb : 1 < b) (n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => iterate hb (add hb n) t

def Lychrel (hb : 1 < b) (n : Nat) : Prop :=
  0 < n ∧ ∀ t, digits hb (iterate hb n t) ≠ (digits hb (iterate hb n t)).reverse

def lead (w : Word b) : Nat := (w.head?.map Fin.val).getD 0

theorem lead_append (x y : Word b) (h : 0 < lead x) : 0 < lead (x ++ y) := by
  cases x with
  | nil => simp [lead] at h
  | cons => exact h

theorem fromLow_correct (hb : 1 < b) (w : Word b) (h : 0 < lead w.reverse) :
    w.length ≤ fromLow w ∧ digits hb (fromLow w) = w := by
  induction w with
  | nil => simp [lead] at h
  | cons d ds ih =>
    have lo : ds.length ≤ fromLow ds ∧ digits hb (fromLow ds) = ds := by
      cases ds with
      | nil => simp [fromLow, digits]
      | cons e es =>
        apply ih
        rw [List.reverse_cons] at h
        have hn : (e :: es).reverse ≠ [] := by simp
        cases he : (e :: es).reverse with
        | nil => contradiction
        | cons => rw [he] at h; exact h
    have pos : ds.length + 1 ≤ d.val + b * fromLow ds := by
      cases ds with
      | nil =>
        simp [lead] at h
        simp [fromLow]
        omega
      | cons e es =>
        have dbl := Nat.mul_le_mul_right (fromLow (e :: es)) (show 2 ≤ b from hb)
        simp only [List.length_cons] at *
        omega
    rw [List.length_cons, fromLow]
    refine ⟨pos, ?_⟩
    rw [digits, dite_eq_right (by omega), Nat.add_mul_div_left _ _ (by omega)]
    simp only [Nat.div_eq_of_lt d.isLt, Nat.zero_add, lo.2]
    congr 1
    apply Fin.ext
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]

theorem correct (hb : 1 < b) (w : Word b) (h : 0 < lead w) :
    w.length ≤ value w ∧ digits hb (value w) = w.reverse := by
  simpa [value] using fromLow_correct hb w.reverse (by simpa using h)

theorem fromLow_append (x y : Word b) :
    fromLow (x ++ y) = fromLow x + b ^ x.length * fromLow y := by
  induction x with
  | nil => simp [fromLow]
  | cons d ds ih =>
    simp only [List.cons_append, List.length_cons, fromLow, ih, Nat.pow_succ]
    grind

theorem value_append (x y : Word b) :
    value (x ++ y) = value x * b ^ y.length + value y := by
  simp only [value, List.reverse_append, fromLow_append, List.length_reverse]
  grind

structure Pair (b : Nat) where
  l : Word b
  r : Word b

def Pair.wrap (p : Pair b) (w : Word b) : Word b := p.l ++ (w ++ p.r)
def mirrorSum (w : Word b) := value w + value w.reverse

theorem sum_wrap (p : Pair b) (w : Word b) (h : p.l.length = p.r.length) :
    mirrorSum (p.wrap w) =
    (value p.l + value p.r.reverse) * b ^ p.l.length * b ^ w.length +
      mirrorSum w * b ^ p.l.length + value p.r + value p.l.reverse := by
  simp only [mirrorSum, Pair.wrap, List.reverse_append, value_append, List.length_reverse,
    List.length_append, h, Nat.pow_add]
  grind

theorem val_wrap (p : Pair b) (w : Word b) (h : p.l.length = p.r.length) :
    value (p.wrap w) = (value p.l * b ^ w.length + value w) * b ^ p.l.length + value p.r := by
  simp only [Pair.wrap, value_append, List.length_append, h, Nat.pow_add]
  grind

abbrev Letter := Fin 3
abbrev Code := List Letter

structure Phase (b : Nat) where
  ends : Pair b
  core : Word b
  tile : Letter → Pair b
  a : Nat
  u : Nat
  v : Nat
  f : Nat
  g : Nat
  grow : Bool

def Phase.middle (p : Phase b) : Code → Word b
  | [] => p.core
  | s :: w => (p.tile s).wrap (p.middle w)

def Phase.word (p : Phase b) (w : Code) := p.ends.wrap (p.middle w)
def pushed (grow : Bool) (w : Code) : Code := if grow then 0 :: w else w
def extra (p q : Phase b) : Pair b := if p.grow then q.tile 0 else ⟨[], []⟩
def scale (p q : Phase b) := b ^ (extra p q).l.length

/-- Two equations survive the insertion of arbitrary balanced pairs. -/
def Fits (p q : Phase b) (x y : Word b) : Prop :=
  b ^ x.length * p.a = b ^ y.length * scale p q ∧
  mirrorSum x + p.u * b ^ x.length + p.v =
    value y * scale p q + p.f * b ^ x.length + p.g

def TileOK (p q : Phase b) (s : Letter) : Prop :=
  let x := p.tile s
  let y := q.tile s
  x.l.length = x.r.length ∧ y.l.length = y.r.length ∧ x.l.length = y.l.length ∧
  value x.l + value x.r.reverse + p.f + p.u * b ^ x.l.length =
    p.f * b ^ x.l.length + p.a * value y.l + p.u ∧
  value x.r + value x.l.reverse + b ^ x.l.length * p.g + p.v =
    scale p q * value y.r + p.g + b ^ x.l.length * p.v

def EndsOK (p q : Phase b) : Prop :=
  let x := p.ends
  let y := q.ends
  x.l.length = x.r.length ∧ y.l.length = y.r.length ∧ x.l.length = y.l.length ∧
  0 < lead x.l ∧ x.l ≠ x.r.reverse ∧
  (extra p q).l.length = (extra p q).r.length ∧ value (extra p q).r = p.g ∧
  value x.l + value x.r.reverse + p.f =
    p.a * (scale p q * value y.l + value (extra p q).l) + p.u ∧
  value x.r + value x.l.reverse = value y.r + b ^ x.l.length * p.v

def Valid (p q : Phase b) : Prop :=
  Fits p q p.core q.core ∧ (∀ s, TileOK p q s) ∧ EndsOK p q

instance (p q : Phase b) : Decidable (Valid p q) := by
  unfold Valid Fits TileOK EndsOK
  dsimp only
  infer_instance

theorem middle_fits {p q : Phase b} (h : Valid p q) (w : Code) :
    Fits p q (p.middle w) (q.middle w) := by
  induction w with
  | nil => exact h.1
  | cons s w ih =>
    obtain ⟨hl, hs⟩ := ih
    obtain ⟨h1, h2, h3, ht, hb⟩ := h.2.1 s
    rw [Phase.middle, Phase.middle]
    unfold Fits
    rw [sum_wrap _ _ h1, val_wrap _ _ h2]
    have len (x : Pair b) (y : Word b) (h : x.l.length = x.r.length) :
        b ^ (x.wrap y).length = b ^ x.l.length * (b ^ y.length * b ^ x.l.length) := by
      simp only [Pair.wrap, List.length_append, Nat.pow_add, h]
    rw [len _ _ h1, len _ _ h2, ← h3]
    constructor
    · grind
    · grind

theorem add_word {p q : Phase b} (hb : 1 < b) (h : Valid p q) (w : Code) :
    add hb (value (p.word w)) = value (q.word (pushed p.grow w)) := by
  obtain ⟨hl, hs⟩ := middle_fits h w
  obtain ⟨h1,h2,h3,h4,_,h6,h7,ht,hd⟩ := h.2.2
  have hw : 0 < lead (p.word w) := lead_append _ _ h4
  rw [add, (correct hb _ hw).2]
  change mirrorSum (p.ends.wrap (p.middle w)) = value (q.ends.wrap (q.middle _))
  have he : q.middle (pushed p.grow w) = (extra p q).wrap (q.middle w) := by
    cases hg : p.grow <;> simp [pushed, extra, hg, Phase.middle, Pair.wrap]
  rw [he, sum_wrap _ _ h1, val_wrap _ _ h2, val_wrap _ _ h6, h7, ← h3]
  have len : b ^ ((extra p q).wrap (q.middle w)).length =
      scale p q * (b ^ (q.middle w).length * scale p q) := by
    simp only [scale, Pair.wrap, List.length_append, Nat.pow_add, h6]
  rw [len]
  change _ = (_ + ((_ + _) * scale p q + _)) * _ + _
  grind

theorem word_safe {p q : Phase b} (hb : 1 < b) (h : Valid p q) (w : Code) :
    0 < value (p.word w) ∧
    digits hb (value (p.word w)) ≠ (digits hb (value (p.word w))).reverse := by
  obtain ⟨h1,_,_,h4,h5,_⟩ := h.2.2
  have hw : 0 < lead (p.word w) := lead_append _ _ h4
  obtain ⟨hlo,he⟩ := correct hb _ hw
  rw [he, List.reverse_reverse]
  constructor
  · have hp : 0 < (p.word w).length := by
      cases hw' : p.word w with
      | nil => simp [hw', lead] at hw
      | cons => simp
    omega
  · intro eq
    apply h5
    have u := eq.symm
    simp only [Phase.word, Pair.wrap, List.reverse_append, List.append_assoc] at u
    exact List.append_inj_left u (by rw [List.length_reverse, h1])

variable {ι : Type}
theorem all_times (hb : 1 < b) (phase : ι → Phase b) (next : ι → ι)
    (ok : ∀ i, Valid (phase i) (phase (next i))) (i : ι) (w : Code) :
    Lychrel hb (value ((phase i).word w)) := by
  refine ⟨(word_safe hb (ok i) w).1, ?_⟩
  intro t
  induction t generalizing i w with
  | zero => exact (word_safe hb (ok i) w).2
  | succ t ih =>
    rw [iterate, add_word hb (ok i)]
    exact ih _ _

theorem unbounded (hb : 1 < b) (phase : ι → Phase b) (next : ι → ι)
    (ok : ∀ i, Valid (phase i) (phase (next i))) (i : ι)
    (hlen : 0 < ((phase i).tile 0).l.length) (n : Nat) :
    ∃ m, n < m ∧ Lychrel hb m := by
  let w : Code := List.replicate (n+1) 0
  refine ⟨value ((phase i).word w), ?_, all_times hb phase next ok i w⟩
  have h : 0 < lead ((phase i).word w) := by
    obtain ⟨_,_,_,hh,_⟩ := (ok i).2.2
    exact lead_append _ _ hh
  have len : ∀ k : Nat, k ≤ ((phase i).middle (List.replicate k 0)).length := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.replicate_succ, Phase.middle, Pair.wrap, List.length_append,
          List.length_append]
      omega
  apply Nat.lt_of_lt_of_le _ (correct hb _ h).1
  have hw : n+1 ≤ ((phase i).middle w).length := len (n+1)
  simp only [Phase.word, Pair.wrap, List.length_append]
  omega

/-- The state is a phase and the list of paired insertions, outside first. -/
def afterSteps (phase : ι → Phase b) (next : ι → ι) :
    Nat → ι → Code → (ι × Code)
  | 0, i, w => (i, w)
  | t + 1, i, w => afterSteps phase next t (next i) (pushed (phase i).grow w)

theorem trajectory (hb : 1 < b) (phase : ι → Phase b) (next : ι → ι)
    (ok : ∀ i, Valid (phase i) (phase (next i))) (t : Nat) (i : ι) (w : Code) :
    iterate hb (value ((phase i).word w)) t =
      value ((phase (afterSteps phase next t i w).1).word (afterSteps phase next t i w).2) := by
  induction t generalizing i w with
  | zero => rfl
  | succ t ih =>
    rw [iterate, add_word hb (ok i), afterSteps]
    exact ih _ _

/-- A literal finite entrance into a proved family. -/
def Joins (target : Nat) : List (Word b) → Prop
  | [] => True
  | x :: xs => 0 < lead x ∧ x ≠ x.reverse ∧
      mirrorSum x = (xs.head?.map value).getD target ∧ Joins target xs

instance (target : Nat) (xs : List (Word b)) : Decidable (Joins target xs) :=
  match xs with
  | [] => isTrue True.intro
  | x :: ys =>
    letI := instDecidableJoins target ys
    inferInstanceAs (Decidable (0 < lead x ∧ x ≠ x.reverse ∧
      mirrorSum x = (ys.head?.map value).getD target ∧ Joins target ys))

theorem entry {hb : 1 < b} {target : Nat} (done : Lychrel hb target)
    {xs : List (Word b)} (h : Joins target xs) :
    Lychrel hb ((xs.head?.map value).getD target) := by
  induction xs with
  | nil => exact done
  | cons x xs ih =>
    rw [Joins] at h
    obtain ⟨hl, hn, hi, hp⟩ := h
    obtain ⟨hlo, hw⟩ := correct hb x hl
    change Lychrel hb (value x)
    constructor
    · cases x with
      | nil => simp [lead] at hl
      | cons => exact Nat.lt_of_lt_of_le (by simp) hlo
    intro t
    cases t with
    | zero =>
      rw [iterate, hw, List.reverse_reverse]
      exact Ne.symm hn
    | succ t =>
      rw [iterate, add, hw]
      change digits hb (iterate hb (mirrorSum x) t) ≠ _
      rw [show value x + value x.reverse = _ from hi, hi]
      exact (ih hp).2 _

/-! Distinct coded trajectories. The middle is aligned by length,
and the left parts are decoded with at most three digits of lookahead. -/

def Phase.left (p : Phase b) (s : Letter) := (p.tile s).l
def Phase.encode (p : Phase b) (w : Code) := w.flatMap p.left
def Phase.high (p : Phase b) (w : Code) := p.ends.l ++ p.encode w

theorem split_middle {p q : Phase b} (h : Valid p q) (w : Code) :
    ∃ r, (p.encode w).length = r.length ∧
      p.middle w = p.encode w ++ (p.core ++ r) := by
  induction w with
  | nil => exact ⟨[], rfl, by simp [Phase.middle, Phase.encode]⟩
  | cons s w ih =>
    obtain ⟨r, hr, hw⟩ := ih
    refine ⟨r ++ (p.tile s).r, ?_, ?_⟩
    · rw [Phase.encode, List.flatMap_cons, List.length_append, List.length_append,
          Phase.left, (h.2.1 s).1, Nat.add_comm, ← hr]
      rfl
    · rw [Phase.middle, Pair.wrap, hw]
      simp [Phase.encode, Phase.left, List.append_assoc]

theorem split_word {p q : Phase b} (h : Valid p q) (w : Code) :
    ∃ r, (p.high w).length = r.length ∧ p.word w = p.high w ++ (p.core ++ r) := by
  obtain ⟨r, hr, hw⟩ := split_middle h w
  refine ⟨r ++ p.ends.r, ?_, ?_⟩
  · simp only [Phase.high, List.length_append, h.2.2.1, hr, Nat.add_comm]
  · rw [Phase.word, Pair.wrap, hw]
    simp [Phase.high, List.append_assoc]

def readDigit (j d : Nat) (x : Word b) := (x[j]?.map Fin.val).getD d

def ReadOK (p : Phase b) (j d : Nat) (tag : Letter → Nat) : Prop :=
  j ≤ 2 ∧ (∀ s t, tag s = tag t → s = t) ∧
  ∀ s, 0 < (p.left s).length ∧ readDigit j d (p.left s) = tag s ∧
    ∀ t, readDigit j d (p.left s ++ p.left t) = tag s ∧
      ∀ u, readDigit j d (p.left s ++ p.left t ++ p.left u) = tag s

instance (p : Phase b) (j d : Nat) (tag : Letter → Nat) : Decidable (ReadOK p j d tag) := by
  unfold ReadOK
  infer_instance

theorem tag_head {p : Phase b} {j d : Nat} {tag : Letter → Nat}
    (h : ReadOK p j d tag) (s : Letter) (w : Code) :
    readDigit j d (p.encode (s :: w)) = tag s := by
  cases w with
  | nil => simpa [Phase.encode] using (h.2.2 s).2.1
  | cons t w =>
    cases w with
    | nil => simpa [Phase.encode] using ((h.2.2 s).2.2 t).1
    | cons u w =>
      have hl : j < (p.left s ++ p.left t ++ p.left u).length := by
        simp only [List.length_append]
        have := h.1
        have h1 := (h.2.2 s).1
        have h2 := (h.2.2 t).1
        have h3 := (h.2.2 u).1
        omega
      simp only [Phase.encode, List.flatMap_cons, ← List.append_assoc, readDigit]
      rw [List.getElem?_append_left hl]
      exact ((h.2.2 s).2.2 t).2 u

theorem decode {p : Phase b} {j d : Nat} {tag : Letter → Nat}
    (h : ReadOK p j d tag) : Function.Injective p.encode := by
  have ne (s : Letter) (w : Code) : p.encode (s :: w) ≠ p.encode [] := by
    have := (h.2.2 s).1
    simp [Phase.encode, List.ne_nil_of_length_pos this]
  intro x y eq
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons t y => exact (ne t y eq.symm).elim
  | cons s x ih =>
    cases y with
    | nil => exact (ne s x eq).elim
    | cons t y =>
      have same : s = t := by
        apply h.2.1
        rw [← tag_head h s x, ← tag_head h t y, eq]
      subst t
      simp only [Phase.encode, List.flatMap_cons] at eq
      exact congrArg (s :: ·) (ih (List.append_cancel_left eq))

def LooksSame (p q : Phase b) : Prop :=
  p.ends.l.take 4 = q.ends.l.take 4 ∧
  p.core.length % 2 = q.core.length % 2 ∧
  (p.core.length = q.core.length → p.core = q.core)

instance (p q : Phase b) : Decidable (LooksSame p q) := by
  unfold LooksSame
  infer_instance

theorem same_word {p p' q q' : Phase b} (hb : 1 < b) (hp : Valid p p') (hq : Valid q q')
    {x y : Code} (e : value (p.word x) = value (q.word y)) : p.word x = q.word y := by
  have eq := congrArg (digits hb) e
  rw [(correct hb _ (show 0 < lead (p.word x) from lead_append _ _ hp.2.2.2.2.2.1)).2,
      (correct hb _ (show 0 < lead (q.word y) from lead_append _ _ hq.2.2.2.2.2.1)).2] at eq
  exact List.reverse_inj.mp eq

theorem necessary {p p' q q' : Phase b} (hb : 1 < b) (hp : Valid p p') (hq : Valid q q')
    (lp : 4 ≤ p.ends.l.length) (lq : 4 ≤ q.ends.l.length)
    {x y : Code} (e : value (p.word x) = value (q.word y)) : LooksSame p q := by
  have eq := same_word hb hp hq e
  have eh := congrArg (List.take 4) eq
  simp only [Phase.word, Pair.wrap, List.take_append_of_le_length lp,
    List.take_append_of_le_length lq] at eh
  obtain ⟨u, hu, eu⟩ := split_word hp x
  obtain ⟨v, hv, ev⟩ := split_word hq y
  rw [eu, ev] at eq
  have el := congrArg List.length eq
  simp only [List.length_append] at el
  refine ⟨eh, by omega, ?_⟩
  intro hl
  exact List.append_inj_left (List.append_inj_right eq (by omega)) hl

theorem word_injective {p q : Phase b} {j d : Nat} {tag : Letter → Nat} (hb : 1 < b)
    (hp : Valid p q) (h : ReadOK p j d tag) :
    Function.Injective (fun w => value (p.word w)) := by
  intro x y e
  have eq := same_word hb hp hp e
  obtain ⟨u, hu, eu⟩ := split_word hp x
  obtain ⟨v, hv, ev⟩ := split_word hp y
  rw [eu, ev] at eq
  have el := congrArg List.length eq
  simp only [List.length_append] at el
  exact decode h (List.append_cancel_left (show p.high x = p.high y from
    List.append_inj_left eq (by omega)))

def Merge (hb : 1 < b) (x y : Nat) : Prop :=
  ∃ u v, iterate hb x u = iterate hb y v

def pad (k : Nat) (w : Code) : Code := List.replicate k 0 ++ w

theorem pad_unique {x y : Code} (hx : x.head? ≠ some 0) (hy : y.head? ≠ some 0)
    {k l : Nat} (e : pad k x = pad l y) : k = l ∧ x = y := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨rfl, e⟩
    | succ l =>
      simp only [pad, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at e
      exact (hx (by rw [e]; rfl)).elim
  | succ k ih =>
    cases l with
    | zero =>
      simp only [pad, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at e
      exact (hy (by rw [← e]; rfl)).elim
    | succ l =>
      simp only [pad, List.replicate_succ, List.cons_append, List.cons.injEq] at e
      exact ⟨congrArg Nat.succ (ih e.2).1, (ih e.2).2⟩

theorem iterate_sum (hb : 1 < b) (x u v : Nat) :
    iterate hb x (u + v) = iterate hb (iterate hb x u) v := by
  induction u generalizing x with
  | zero => simp [iterate]
  | succ u ih => rw [Nat.succ_add, iterate, iterate, ih]

theorem cycles {hb : 1 < b} {f : Code → Nat} {p s : Nat}
    (h : ∀ w, iterate hb (f w) p = f (pad s w)) (w : Code) (m k : Nat) :
    iterate hb (f (pad k w)) (p*m) = f (pad (s*m+k) w) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [Nat.mul_succ, iterate_sum, ih, h, Nat.mul_succ]
    simp only [pad, ← List.append_assoc, List.replicate_append_replicate]
    congr 3
    omega

theorem align {hb : 1 < b} {f g : Code → Nat} {p s : Nat} (hp : 0 < p)
    (hf : ∀ w, iterate hb (f w) p = f (pad s w))
    (hg : ∀ w, iterate hb (g w) p = g (pad s w))
    {x y : Code} {k l : Nat} (e : Merge hb (f (pad k x)) (g (pad l y))) :
    ∃ m n j, j < p ∧ f (pad (s*m+k) x) = iterate hb (g (pad (s*n+l) y)) j := by
  obtain ⟨u, v, h⟩ := e
  have hu : u ≤ p*u := by simpa using Nat.mul_le_mul_right u hp
  let r := p*u-u
  have eq := congrArg (fun z => iterate hb z r) h
  change iterate hb (iterate hb _ _) _ = iterate hb (iterate hb _ _) _ at eq
  rw [← iterate_sum, ← iterate_sum, show u + r = p*u by unfold r; omega, cycles hf] at eq
  refine ⟨u, (v+r)/p, (v+r)%p, Nat.mod_lt _ hp, ?_⟩
  rw [← cycles hg, ← iterate_sum, Nat.div_add_mod, eq]

theorem first_index (phase : ι → Phase b) (next : ι → ι) (t : Nat) (i : ι) (w : Code) :
    (afterSteps phase next t i w).1 = (afterSteps phase next t i []).1 := by
  induction t generalizing i w with
  | zero => rfl
  | succ t ih =>
    rw [afterSteps, afterSteps, ih (next i) (pushed (phase i).grow w),
      ih (next i) (pushed (phase i).grow [])]

variable {p : Nat} [NeZero p]

def Distinct (phase : Fin p → Phase b) (next : Fin p → Fin p) : Prop :=
  ∀ i, 4 ≤ (phase i).ends.l.length ∧
    (afterSteps phase next i.val 0 []).1 = i ∧
    (LooksSame (phase 0) (phase i) → i.val = 0)

instance (phase : Fin p → Phase b) (next : Fin p → Fin p) : Decidable (Distinct phase next) := by
  unfold Distinct
  infer_instance

theorem separates (hb : 1 < b) (phase : Fin p → Phase b) (next : Fin p → Fin p)
    (ok : ∀ i, Valid (phase i) (phase (next i))) (dist : Distinct phase next)
    {s j d : Nat} {tag : Letter → Nat} (rd : ReadOK (phase 0) j d tag)
    (ret : ∀ w, iterate hb (value ((phase 0).word w)) p = value ((phase 0).word (pad s w)))
    {x y : Code} {k l : Nat} (hx : x.head? ≠ some 0) (hy : y.head? ≠ some 0)
    (hk : k < s) (hl : l < s)
    (e : Merge hb (value ((phase 0).word (pad k x))) (value ((phase 0).word (pad l y)))) :
    k = l ∧ x = y := by
  let f := fun w => value ((phase 0).word w)
  obtain ⟨m,n,t,ht,eq⟩ := align (f:=f) (g:=f) (p:=p) (s:=s) (Nat.pos_of_ne_zero (NeZero.ne p)) ret ret e
  have tz : t = 0 := by
    let i : Fin p := ⟨t, ht⟩
    have hidx : (afterSteps phase next t 0 (pad (s*n+l) y)).1 = i :=
      (first_index ..).trans (dist i).2.1
    unfold f at eq
    rw [trajectory hb phase next ok, hidx] at eq
    exact (dist i).2.2 (necessary hb (ok 0) (ok i) (dist 0).1 (dist i).1 eq)
  rw [tz, iterate] at eq
  obtain ⟨hs,hw⟩ := pad_unique hx hy (word_injective hb (ok 0) rd eq)
  have hm := congrArg (· % s) hs
  rw [Nat.add_comm (s*m), Nat.add_comm (s*n), Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at hm
  exact ⟨hm, hw⟩
namespace Ternary

def row0 : Phase 3 :=
  ⟨⟨[1,0,2,2,1,0,2], [2,2,0,1,0,0,0]⟩,
   [0,0,2,1,2,1,0,0,1,0,0,2,2,2,2,1,1,2,1,2,1,0,0,2,2,2,2,2,1,0,0,1,1,0,2,1,2,1,1,2,0,1,0,0,1,2,2,2,2,2,1,1,0,2,1,2,2,0,2,0,0,0,1,0,1,0,0,1,2,0,2,0],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,2,1,2,1,0,0,1,0,0,2,1,2,1,2,2,1,0,2,0,2], [2,2,0,1,0,1,2,2,1,2,2,0,1,0,1,0,0,1,2,0,2,0]⟩ else
    ⟨[0,0,1,0,1,0,0,1,2,0,1,1,1,0,1,2,2,1,2,2,0,0], [2,2,2,1,2,1,2,2,1,0,2,1,1,1,2,1,0,0,1,0,0,2]⟩),
   1, 0, 1, 0, 0, false⟩

def row1 : Phase 3 :=
  ⟨⟨[1,1,0,0,2,0,1], [1,2,2,0,2,0,1]⟩,
   [1,0,0,1,0,1,0,1,1,1,1,0,0,2,0,1,1,1,0,2,2,2,0,2,2,2,2,0,1,0,1,2,0,2,1,1,1,0,2,0,1,1,0,2,1,2,2,2,1,2,2,0,0,1,1,1,1,0,1,2,2,0,1,1,1,0,2,1,0,2,2,1],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[1,0,0,1,0,1,0,1,1,1,1,2,1,1,1,2,0,1,2,0,0,1], [1,2,2,1,2,1,2,1,1,1,1,0,1,1,1,0,2,1,0,2,2,1]⟩ else
    ⟨[2,0,1,1,1,0,2,1,0,2,0,0,1,2,1,2,1,1,1,1,2,2], [0,0,2,1,1,1,2,0,1,2,0,2,2,1,0,1,0,1,1,1,1,0]⟩),
   1, 0, 1, 0, 0, false⟩

def row2 : Phase 3 :=
  ⟨⟨[2,1,2,1,1,2,2], [0,0,1,0,2,1,2]⟩,
   [2,2,2,1,2,0,0,2,2,2,2,0,0,0,0,2,2,2,2,0,0,2,0,1,2,2,1,2,0,1,0,0,1,1,1,2,2,2,1,1,0,2,1,0,2,2,2,2,1,0,1,2,2,1,2,2,2,1,0,2,2,1,2,2,2,1,0,1,2,0,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,2,1,2,0,0,2,2,2,2,1,0,0,0,1,2,1,0,2,2,2], [0,0,0,1,0,2,2,0,0,0,0,1,2,2,2,1,0,1,2,0,0,0]⟩ else
    ⟨[2,1,2,2,2,1,0,1,2,1,2,1,1,0,2,2,0,0,0,0,2,2], [0,0,1,0,0,0,1,2,1,0,1,0,1,1,2,0,0,2,2,2,2,0]⟩),
   3, 0, 0, 1, 0, false⟩

def row3 : Phase 3 :=
  ⟨⟨[1,2,0,1,2,0,0], [2,2,2,2,2,0,1]⟩,
   [0,0,0,0,1,0,0,2,2,2,2,0,2,2,0,2,2,2,2,1,0,0,0,1,0,2,2,1,1,0,2,2,1,0,0,1,2,2,0,2,2,0,2,2,1,2,1,2,1,2,1,1,0,0,1,2,2,1,1,1,0,0,1,2,2,1,1,1,1,0,2,2,2],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,0,0,1,0,0,2,2,2,2,0,1,0,0,1,1,1,1,2,0,0], [2,2,2,1,2,2,0,0,0,0,2,1,2,2,1,1,1,1,0,2,2,2]⟩ else
    ⟨[0,0,1,2,2,1,1,1,1,0,2,2,2,1,2,2,0,0,0,0,2,0], [2,2,1,0,0,1,1,1,1,2,0,0,0,1,0,0,2,2,2,2,0,2]⟩),
   1, 0, 1, 0, 0, true⟩

def row4 : Phase 3 :=
  ⟨⟨[1,0,0,0,1,1,2], [0,0,2,0,2,2,2]⟩,
   [2,2,2,0,2,1,2,1,2,2,0,1,0,0,2,1,2,2,0,1,0,1,2,0,2,2,1,1,0,0,2,0,0,2,1,1,2,0,1,0,1,0,2,0,0,1,1,1,2,0,1,1,0,2,1,2,2,0,2,0,2,1,1,2,2,0,1,1,2,1,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,2,0,2,1,2,1,2,2,0,2,1,0,0,2,1,1,0,1,2,2], [0,0,0,2,0,1,0,1,0,0,2,0,1,2,2,0,1,1,2,1,0,0]⟩ else
    ⟨[2,1,1,2,2,0,1,1,2,1,0,0,2,0,1,0,1,0,0,2,1,2], [0,0,1,1,0,0,2,1,1,0,1,2,2,0,2,1,2,1,2,2,0,1]⟩),
   3, 0, 0, 1, 0, false⟩

def row5 : Phase 3 :=
  ⟨⟨[1,0,2,2,1,0,2], [2,2,0,1,0,0,0]⟩,
   [0,0,0,1,0,1,0,0,1,2,0,2,0,1,0,0,1,2,0,2,1,2,0,0,0,1,0,2,1,0,2,2,1,1,0,2,1,0,2,0,0,1,2,2,0,2,0,1,0,2,2,2,1,2,0,1,2,0,2,2,1,0,2,1,2,1,0,0,1,0,0,2,2],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,0,1,0,1,0,0,1,2,0,1,1,1,0,1,2,2,1,2,2,0], [2,2,1,2,1,2,2,1,0,2,1,1,1,2,1,0,0,1,0,0,2,2]⟩ else
    ⟨[0,0,2,1,2,1,0,0,1,0,0,2,1,2,1,2,2,1,0,2,0,2], [2,2,0,1,0,1,2,2,1,2,2,0,1,0,1,0,0,1,2,0,2,0]⟩),
   1, 0, 1, 0, 0, false⟩

def row6 : Phase 3 :=
  ⟨⟨[1,1,0,0,2,0,1], [1,2,2,0,2,0,1]⟩,
   [2,2,0,1,1,1,0,2,1,0,2,2,2,0,2,1,1,0,1,2,0,1,2,2,0,2,1,1,2,0,2,0,1,1,2,2,2,2,2,1,2,1,1,2,2,1,0,2,1,0,0,2,0,1,1,1,0,1,0,0,2,0,0,1,0,1,0,1,1,1,1,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,0,1,1,1,0,2,1,0,2,0,0,1,2,1,2,1,1,1,1,2], [0,2,1,1,1,2,0,1,2,0,2,2,1,0,1,0,1,1,1,1,0,0]⟩ else
    ⟨[1,0,0,1,0,1,0,1,1,1,1,2,1,1,1,2,0,1,2,0,0,1], [1,2,2,1,2,1,2,1,1,1,1,0,1,1,1,0,2,1,0,2,2,1]⟩),
   1, 0, 1, 0, 0, false⟩

def row7 : Phase 3 :=
  ⟨⟨[2,1,2,1,1,2,2], [0,0,1,0,2,1,2]⟩,
   [2,2,1,2,2,2,1,0,1,2,0,0,1,0,2,2,1,2,0,0,1,0,2,2,2,1,2,0,2,0,0,2,1,0,2,2,2,2,2,0,0,2,1,0,1,2,2,1,2,0,0,0,1,0,2,1,1,2,2,1,1,2,2,1,2,0,0,2,2,2,2,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,1,2,2,2,1,0,1,2,1,2,1,1,0,2,2,0,0,0,0,2], [0,1,0,0,0,1,2,1,0,1,0,1,1,2,0,0,2,2,2,2,0,0]⟩ else
    ⟨[2,2,2,1,2,0,0,2,2,2,2,1,0,0,0,1,2,1,0,2,2,2], [0,0,0,1,0,2,2,0,0,0,0,1,2,2,2,1,0,1,2,0,0,0]⟩),
   1, 0, 0, 1, 2, true⟩

def row8 : Phase 3 :=
  ⟨⟨[1,2,0,1,2,0,0], [2,2,2,2,2,0,1]⟩,
   [0,0,1,2,2,1,1,1,1,0,2,2,2,2,2,2,0,0,2,0,2,1,0,0,2,0,2,0,0,0,2,1,1,1,2,2,2,2,1,0,2,1,1,1,1,0,2,0,1,2,2,0,2,1,0,1,0,2,1,2,0,0,0,1,0,0,2,2,2,2,0,2],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,1,2,2,1,1,1,1,0,2,2,2,1,2,2,0,0,0,0,2,0], [2,2,1,0,0,1,1,1,1,2,0,0,0,1,0,0,2,2,2,2,0,2]⟩ else
    ⟨[0,0,0,1,0,0,2,2,2,2,0,1,0,0,1,1,1,1,2,0,0,0], [2,2,2,2,1,2,2,0,0,0,0,2,1,2,2,1,1,1,1,0,2,2]⟩),
   3, 2, 1, 0, 0, false⟩

def row9 : Phase 3 :=
  ⟨⟨[1,0,0,0,1,1,2], [0,0,2,0,2,2,2]⟩,
   [2,2,1,1,2,2,0,1,1,2,1,0,0,2,1,1,2,1,1,1,0,0,0,2,1,2,2,2,1,1,2,1,0,2,0,2,2,2,1,2,2,1,0,1,1,1,2,2,2,2,0,1,0,0,0,0,2,0,2,1,1,2,2,0,2,1,2,1,2,2,0,1,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,1,1,2,2,0,1,1,2,1,0,0,2,0,1,0,1,0,0,2,1], [0,1,1,0,0,2,1,1,0,1,2,2,0,2,1,2,1,2,2,0,1,0]⟩ else
    ⟨[2,2,2,0,2,1,2,1,2,2,0,2,1,0,0,2,1,1,0,1,2,2], [0,0,0,2,0,1,0,1,0,0,2,0,1,2,2,0,1,1,2,1,0,0]⟩),
   1, 0, 0, 1, 2, true⟩

def row10 : Phase 3 :=
  ⟨⟨[1,0,2,2,1,0,2], [2,2,0,1,0,0,0]⟩,
   [0,0,2,1,2,1,0,0,1,0,0,2,2,1,0,2,1,1,1,1,0,1,1,2,1,2,2,1,0,0,0,0,0,1,2,2,2,1,2,2,0,0,0,0,0,1,2,2,1,1,0,1,0,1,1,2,1,2,1,0,2,0,1,0,1,0,0,1,2,0,2,0],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,2,1,2,1,0,0,1,0,0,2,1,2,1,2,2,1,0,2,0,2], [2,2,0,1,0,1,2,2,1,2,2,0,1,0,1,0,0,1,2,0,2,0]⟩ else
    ⟨[0,0,1,0,1,0,0,1,2,0,1,1,1,0,1,2,2,1,2,2,0,0], [2,2,2,1,2,1,2,2,1,0,2,1,1,1,2,1,0,0,1,0,0,2]⟩),
   1, 0, 1, 0, 0, false⟩

def row11 : Phase 3 :=
  ⟨⟨[1,1,0,0,2,0,1], [1,2,2,0,2,0,1]⟩,
   [1,0,0,1,0,1,0,1,1,1,1,2,0,0,0,1,0,2,2,1,1,2,0,1,1,2,0,1,0,0,0,1,0,1,1,2,2,1,0,2,0,0,0,0,2,1,2,1,0,2,1,1,2,0,0,1,1,0,0,0,1,0,1,1,1,0,2,1,0,2,2,1],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[1,0,0,1,0,1,0,1,1,1,1,2,1,1,1,2,0,1,2,0,0,1], [1,2,2,1,2,1,2,1,1,1,1,0,1,1,1,0,2,1,0,2,2,1]⟩ else
    ⟨[2,0,1,1,1,0,2,1,0,2,0,0,1,2,1,2,1,1,1,1,2,2], [0,0,2,1,1,1,2,0,1,2,0,2,2,1,0,1,0,1,1,1,1,0]⟩),
   1, 0, 1, 0, 0, false⟩

def row12 : Phase 3 :=
  ⟨⟨[2,1,2,1,1,2,2], [0,0,1,0,2,1,2]⟩,
   [2,2,2,1,2,0,0,2,2,2,2,0,0,0,0,2,2,0,0,1,0,0,2,2,0,1,2,0,0,0,0,1,2,2,0,2,1,2,1,2,1,0,0,1,0,2,1,2,2,0,1,0,0,2,2,1,2,0,0,1,0,1,2,2,2,1,0,1,2,0,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,2,1,2,0,0,2,2,2,2,1,0,0,0,1,2,1,0,2,2,2], [0,0,0,1,0,2,2,0,0,0,0,1,2,2,2,1,0,1,2,0,0,0]⟩ else
    ⟨[2,1,2,2,2,1,0,1,2,1,2,1,1,0,2,2,0,0,0,0,2,2], [0,0,1,0,0,0,1,2,1,0,1,0,1,1,2,0,0,2,2,2,2,0]⟩),
   3, 0, 0, 1, 0, false⟩

def row13 : Phase 3 :=
  ⟨⟨[1,2,0,1,2,0,0], [2,2,2,2,2,0,1]⟩,
   [0,0,0,0,1,0,0,2,2,2,2,0,0,1,0,1,2,0,2,2,1,0,2,0,2,0,0,1,0,1,0,1,0,2,1,0,1,1,0,1,1,2,0,0,1,1,2,0,0,1,2,1,0,2,0,0,1,1,0,0,1,1,1,2,2,1,1,1,1,0,2,2,2],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,0,0,1,0,0,2,2,2,2,0,1,0,0,1,1,1,1,2,0,0], [2,2,2,1,2,2,0,0,0,0,2,1,2,2,1,1,1,1,0,2,2,2]⟩ else
    ⟨[0,0,1,2,2,1,1,1,1,0,2,2,2,1,2,2,0,0,0,0,2,0], [2,2,1,0,0,1,1,1,1,2,0,0,0,1,0,0,2,2,2,2,0,2]⟩),
   1, 0, 1, 0, 0, true⟩

def row14 : Phase 3 :=
  ⟨⟨[1,0,0,0,1,1,2], [0,0,2,0,2,2,2]⟩,
   [2,2,2,0,2,1,2,1,2,2,0,1,1,1,1,0,0,1,0,1,1,2,1,1,2,0,2,2,1,1,1,0,2,0,1,1,2,1,2,0,2,0,0,1,1,2,2,0,2,2,1,1,2,1,2,1,0,2,0,1,1,2,1,2,2,0,1,1,2,1,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,2,0,2,1,2,1,2,2,0,2,1,0,0,2,1,1,0,1,2,2], [0,0,0,2,0,1,0,1,0,0,2,0,1,2,2,0,1,1,2,1,0,0]⟩ else
    ⟨[2,1,1,2,2,0,1,1,2,1,0,0,2,0,1,0,1,0,0,2,1,2], [0,0,1,1,0,0,2,1,1,0,1,2,2,0,2,1,2,1,2,2,0,1]⟩),
   3, 0, 0, 1, 0, false⟩

def row15 : Phase 3 :=
  ⟨⟨[1,0,2,2,1,0,2], [2,2,0,1,0,0,0]⟩,
   [0,0,0,1,0,1,0,0,1,2,0,2,2,2,2,0,0,2,0,2,1,0,1,1,1,0,0,2,0,2,1,2,0,0,0,0,1,0,2,2,2,2,1,2,0,1,2,0,0,1,1,1,0,0,2,0,1,1,0,2,0,0,0,1,2,1,0,0,1,0,0,2,2],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,0,1,0,1,0,0,1,2,0,1,1,1,0,1,2,2,1,2,2,0], [2,2,1,2,1,2,2,1,0,2,1,1,1,2,1,0,0,1,0,0,2,2]⟩ else
    ⟨[0,0,2,1,2,1,0,0,1,0,0,2,1,2,1,2,2,1,0,2,0,2], [2,2,0,1,0,1,2,2,1,2,2,0,1,0,1,0,0,1,2,0,2,0]⟩),
   1, 0, 1, 0, 0, false⟩

def row16 : Phase 3 :=
  ⟨⟨[1,1,0,0,2,0,1], [1,2,2,0,2,0,1]⟩,
   [2,2,0,1,1,1,0,2,1,0,1,0,0,1,2,1,1,2,2,2,1,1,2,2,1,1,0,0,1,2,0,1,2,2,2,0,2,1,0,0,0,2,0,1,1,0,2,0,1,2,2,1,1,2,2,2,1,2,0,1,2,2,1,1,0,1,0,1,1,1,1,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,0,1,1,1,0,2,1,0,2,0,0,1,2,1,2,1,1,1,1,2], [0,2,1,1,1,2,0,1,2,0,2,2,1,0,1,0,1,1,1,1,0,0]⟩ else
    ⟨[1,0,0,1,0,1,0,1,1,1,1,2,1,1,1,2,0,1,2,0,0,1], [1,2,2,1,2,1,2,1,1,1,1,0,1,1,1,0,2,1,0,2,2,1]⟩),
   1, 0, 1, 0, 0, false⟩

def row17 : Phase 3 :=
  ⟨⟨[2,1,2,1,1,2,2], [0,0,1,0,2,1,2]⟩,
   [2,2,1,2,2,2,1,0,1,2,0,0,0,0,0,1,0,2,2,2,0,0,2,1,2,1,2,1,0,0,1,0,2,2,2,2,1,2,0,0,0,0,1,0,2,0,2,2,0,2,2,0,0,2,2,2,0,0,2,2,2,2,2,1,2,0,0,2,2,2,2,0,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,1,2,2,2,1,0,1,2,1,2,1,1,0,2,2,0,0,0,0,2], [0,1,0,0,0,1,2,1,0,1,0,1,1,2,0,0,2,2,2,2,0,0]⟩ else
    ⟨[2,2,2,1,2,0,0,2,2,2,2,1,0,0,0,1,2,1,0,2,2,2], [0,0,0,1,0,2,2,0,0,0,0,1,2,2,2,1,0,1,2,0,0,0]⟩),
   1, 0, 0, 1, 2, true⟩

def row18 : Phase 3 :=
  ⟨⟨[1,2,0,1,2,0,0], [2,2,2,2,2,0,1]⟩,
   [0,0,1,2,2,1,1,1,1,0,2,2,2,2,2,1,1,2,2,1,0,1,2,1,0,1,1,1,2,0,2,1,0,0,0,2,0,1,2,2,2,0,2,0,2,2,2,1,0,1,1,0,1,2,2,1,0,2,0,0,0,0,0,1,0,0,2,2,2,2,0,2],
   (fun j => if j = 0 then ⟨[0], [2]⟩ else
    if j = 1 then ⟨[0,0,1,2,2,1,1,1,1,0,2,2,2,1,2,2,0,0,0,0,2,0], [2,2,1,0,0,1,1,1,1,2,0,0,0,1,0,0,2,2,2,2,0,2]⟩ else
    ⟨[0,0,0,1,0,0,2,2,2,2,0,1,0,0,1,1,1,1,2,0,0,0], [2,2,2,2,1,2,2,0,0,0,0,2,1,2,2,1,1,1,1,0,2,2]⟩),
   3, 2, 1, 0, 0, false⟩

def row19 : Phase 3 :=
  ⟨⟨[1,0,0,0,1,1,2], [0,0,2,0,2,2,2]⟩,
   [2,2,1,1,2,2,0,1,1,2,1,0,0,0,0,1,2,0,2,1,2,1,0,0,1,2,1,1,1,0,0,0,0,2,2,1,2,2,2,0,0,1,0,0,0,1,1,0,1,2,0,2,1,0,2,1,2,2,1,2,2,2,2,0,2,1,2,1,2,2,0,1,0],
   (fun j => if j = 0 then ⟨[2], [0]⟩ else
    if j = 1 then ⟨[2,2,1,1,2,2,0,1,1,2,1,0,0,2,0,1,0,1,0,0,2,1], [0,1,1,0,0,2,1,1,0,1,2,2,0,2,1,2,1,2,2,0,1,0]⟩ else
    ⟨[2,2,2,0,2,1,2,1,2,2,0,2,1,0,0,2,1,1,0,1,2,2], [0,0,0,2,0,1,0,1,0,0,2,0,1,2,2,0,1,1,2,1,0,0]⟩),
   1, 0, 0, 1, 2, true⟩

def phase (i : Fin 20) : Phase 3 :=
  if i.val = 0 then row0 else
  if i.val = 1 then row1 else
  if i.val = 2 then row2 else
  if i.val = 3 then row3 else
  if i.val = 4 then row4 else
  if i.val = 5 then row5 else
  if i.val = 6 then row6 else
  if i.val = 7 then row7 else
  if i.val = 8 then row8 else
  if i.val = 9 then row9 else
  if i.val = 10 then row10 else
  if i.val = 11 then row11 else
  if i.val = 12 then row12 else
  if i.val = 13 then row13 else
  if i.val = 14 then row14 else
  if i.val = 15 then row15 else
  if i.val = 16 then row16 else
  if i.val = 17 then row17 else
  if i.val = 18 then row18 else
  row19

def nextPhase (i : Fin 20) := i + 1

theorem valid : ∀ i, Valid (phase i) (phase (nextPhase i)) := by decide +kernel

theorem every_code (w : Code) : Lychrel (b := 3) (by decide) (value (row0.word w)) :=
  all_times (by decide) phase nextPhase valid 0 w

theorem arbitrarily_large (n : Nat) : ∃ m, n < m ∧ Lychrel (b := 3) (by decide) m :=
  unbounded (by decide) phase nextPhase valid 0 (by decide) n

set_option maxRecDepth 8192 in
theorem seed : Lychrel (b := 3) (by decide) (47106480716982528063238617216632341636176 : Nat) :=
  every_code []

theorem returns (w : Code) :
    iterate (b := 3) (by decide) (value (row0.word w)) 20 =
      value (row0.word (List.replicate 6 0 ++ w)) :=
  trajectory (by decide) phase nextPhase valid 20 0 w

def entrance : List (Word 3) :=
  [[1,0,0,0,0,0,0,1,0,0,0,1,1,2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,2,0,2,2,2,1,1,1,2,1,0,0,2,2,0,1,2,1,1,2,2,2,0,0,1,2,0,1,2,0,1,0,0],
   [1,0,1,0,2,1,1,0,1,0,1,1,1,1,1,1,2,1,0,2,2,0,0,2,0,1,1,2,0,2,1,1,2,1,2,1,1,2,0,1,0,0,2,2,0,1,2,1,2,2,1,0,0,0,2,0,0,1,2,0,1,0,1],
   [2,0,2,1,1,2,1,1,0,0,1,2,0,1,1,0,1,2,1,2,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0,0,1,0,0,1,2,1,1,0,2,0,1,0,2,1,1,1,0,0,2,0,1,0,2,0,2],
   [1,1,1,1,2,0,0,0,1,0,2,0,0,2,1,2,1,1,0,0,1,0,1,1,0,2,1,0,2,0,2,2,0,2,2,0,2,0,1,2,0,1,2,1,1,0,0,0,0,2,2,0,0,2,1,0,2,0,2,2,2,1,1,1],
   [1,0,0,0,1,1,2,0,2,1,2,1,0,1,2,0,2,1,1,0,1,2,2,2,2,0,0,2,0,0,0,2,0,0,1,2,2,2,2,0,2,1,2,2,2,1,0,1,2,0,1,1,0,1,1,1,1,2,1,0,2,0,2,2,2],
   [1,0,2,2,1,0,2,1,0,1,0,0,2,1,0,0,1,1,2,1,2,1,2,2,1,1,1,0,1,2,2,1,2,0,2,2,0,0,1,2,1,2,1,2,2,0,1,2,0,1,1,0,2,1,0,1,0,1,0,0,2,0,1,0,0,0],
   [1,1,0,0,1,2,2,1,1,1,1,1,1,0,0,1,2,2,2,0,0,1,2,1,1,0,0,1,2,0,2,1,0,0,1,1,2,1,2,1,0,1,1,2,1,0,0,1,1,2,1,1,1,0,0,1,1,1,1,2,2,2,0,2,0,1],
   [2,1,2,1,1,2,1,2,2,2,2,1,1,1,2,0,2,1,0,0,1,0,1,2,2,0,2,1,1,0,0,2,0,1,0,1,0,1,0,1,1,0,0,1,2,0,1,1,1,1,2,1,1,1,2,0,0,0,0,2,2,0,0,2,1,2],
   [1,2,0,1,1,2,2,1,0,0,0,0,1,0,0,1,0,0,2,1,1,1,2,2,2,2,2,0,1,2,0,1,2,1,1,2,1,0,2,2,0,1,2,2,2,2,1,1,2,0,1,0,1,0,0,1,0,0,0,0,1,1,1,2,2,0,1],
   [1,0,0,0,1,0,1,0,1,0,0,0,1,1,0,1,1,1,1,2,0,0,1,2,2,2,1,0,0,0,2,2,1,1,0,1,0,2,0,1,0,0,1,2,2,2,1,0,0,1,0,1,1,1,0,1,1,0,0,0,2,1,1,0,0,2,2,2],
   [1,0,2,2,0,1,1,2,2,1,0,0,1,2,1,1,2,2,1,2,2,0,2,1,2,2,0,1,0,1,1,1,2,2,1,2,0,0,1,0,1,0,2,1,2,2,0,1,0,2,2,1,2,2,1,1,2,1,0,0,1,2,2,1,1,1,0,0,0],
   [1,1,0,0,2,0,1,2,0,1,0,2,1,1,0,1,2,1,1,1,2,2,0,1,2,0,2,1,1,1,2,2,0,2,0,1,2,1,2,1,1,2,0,1,2,0,2,2,0,2,1,1,2,1,0,1,0,1,0,2,1,2,0,2,2,0,2,0,1],
   [2,1,2,1,1,2,2,1,2,0,1,0,1,2,1,0,2,0,0,1,0,1,2,2,1,2,0,1,0,0,2,1,0,0,1,1,0,1,2,0,0,0,2,2,1,2,0,2,0,1,0,0,1,2,0,2,2,0,1,0,2,1,2,0,1,0,2,1,2],
   [1,2,0,1,2,0,0,2,0,1,0,2,1,1,1,2,0,0,0,0,2,1,1,0,2,0,1,2,1,0,1,1,2,0,1,2,1,1,0,1,0,0,2,0,2,0,2,0,0,0,2,0,1,0,2,2,2,0,0,2,1,2,0,1,2,2,2,2,0,1],
   [1,0,0,0,1,1,2,1,2,2,2,2,2,2,1,1,1,0,1,0,2,2,1,1,2,2,2,2,1,1,0,2,2,0,2,1,0,2,0,1,2,0,2,1,1,2,2,2,1,1,2,2,0,1,1,2,1,0,1,2,2,2,2,2,2,0,2,0,2,2,2],
   [1,0,2,2,1,0,2,2,1,2,2,2,2,1,0,0,0,2,1,2,0,2,1,0,1,2,2,1,1,0,2,0,1,0,0,0,0,0,0,0,0,2,2,1,1,1,2,2,1,0,1,1,2,1,2,0,1,0,0,1,2,2,2,2,1,1,2,0,1,0,0,0],
   [1,1,0,0,2,0,1,1,1,2,2,2,0,1,0,1,1,2,0,1,2,0,1,2,1,2,1,0,0,0,1,0,1,0,0,0,0,0,0,1,1,2,0,0,0,1,2,0,1,2,0,2,2,0,1,0,1,0,2,1,2,2,2,1,1,0,2,2,0,2,0,1],
   [2,1,2,1,1,2,2,0,0,2,2,1,2,0,0,2,2,0,1,1,1,1,1,0,2,1,2,0,0,1,0,1,2,0,0,0,0,0,0,2,2,0,0,0,1,0,1,2,1,0,1,2,0,1,0,1,2,1,0,2,2,2,1,2,2,2,0,1,0,2,1,2],
   [1,2,0,1,2,0,0,2,0,0,1,2,1,1,0,2,2,0,0,2,2,0,2,1,2,1,2,2,1,0,1,1,1,1,0,0,0,0,0,1,2,0,0,1,0,2,0,0,1,1,2,0,0,1,2,1,1,1,1,1,2,1,2,1,0,0,1,2,2,2,2,0,1],
   [1,0,0,0,1,1,2,1,2,0,2,1,1,0,2,2,1,0,2,0,0,2,1,2,0,0,2,0,1,1,1,1,2,0,2,0,0,0,0,1,0,0,1,1,1,2,1,2,2,1,0,1,1,0,0,2,2,1,0,2,0,1,1,0,1,0,2,2,0,2,0,2,2,2],
   [1,0,2,2,1,0,2,2,0,2,1,2,2,2,1,2,0,0,0,1,0,1,0,2,2,2,0,1,2,0,2,2,2,2,1,0,0,0,0,1,0,1,0,0,0,0,0,2,1,2,2,0,0,0,0,1,2,0,0,0,1,0,2,2,2,2,0,1,1,2,0,1,0,0,0],
   [1,1,0,0,2,0,1,0,1,2,1,2,1,2,2,2,0,0,2,2,0,1,1,0,2,1,2,0,2,1,0,0,0,0,1,1,0,0,0,1,2,0,2,2,2,1,0,0,2,2,1,2,0,1,0,2,2,0,1,0,0,0,2,2,1,1,1,1,0,2,2,0,2,0,1],
   [2,1,2,1,1,2,1,2,0,1,0,2,0,2,2,2,1,1,2,1,0,2,2,0,1,1,1,0,2,2,2,2,2,1,0,2,0,0,1,0,0,0,2,2,2,2,2,1,2,1,0,2,1,2,1,2,1,0,2,0,0,0,1,2,0,0,2,1,2,0,1,0,2,1,2],
   [1,2,0,1,2,0,0,1,0,2,1,1,1,2,0,0,0,0,2,1,0,2,2,0,2,2,0,0,2,2,2,2,2,1,1,0,2,1,0,1,2,0,2,2,2,2,2,1,2,0,2,2,0,1,1,2,1,0,2,0,2,2,2,2,1,0,2,0,1,0,2,2,2,2,0,1],
   [1,0,0,0,1,1,2,0,2,1,1,2,0,1,1,2,2,1,0,0,0,0,1,0,1,2,1,1,0,1,2,2,2,2,0,2,0,0,1,2,0,2,2,1,2,2,2,2,0,2,1,2,1,1,1,0,2,2,2,2,1,0,0,2,0,2,2,1,0,2,1,0,2,0,2,2,2],
   [1,0,2,2,1,0,2,1,0,0,0,1,1,1,0,2,0,1,0,2,2,2,0,2,2,0,2,0,0,1,1,2,2,2,1,0,1,0,2,2,2,1,2,0,1,2,2,2,0,1,1,0,1,2,1,2,1,0,0,0,1,0,2,2,0,1,2,1,0,0,0,0,2,0,1,0,0,0],
   [1,1,0,0,1,2,2,1,0,0,2,0,2,2,0,1,0,2,1,0,0,1,0,1,1,1,2,1,1,2,1,2,2,0,2,0,0,0,2,1,2,2,2,2,1,2,2,0,1,1,1,2,2,2,1,0,0,2,2,0,2,1,1,2,2,0,0,1,0,0,1,2,2,2,0,2,0,1],
   [2,1,2,1,1,2,1,2,0,1,0,1,0,1,2,2,2,1,1,2,2,1,1,0,1,1,2,0,0,0,2,2,1,2,2,0,0,0,1,1,0,0,0,1,2,2,1,2,1,0,0,2,1,0,2,0,1,2,2,2,1,2,0,0,1,2,1,0,0,1,0,2,2,0,0,2,1,2],
   [1,2,0,1,1,2,2,0,2,1,1,1,0,0,0,0,0,2,0,1,2,1,2,1,2,2,0,1,0,0,2,2,1,1,2,0,0,0,0,2,2,0,0,1,1,2,1,1,1,1,0,1,1,2,1,2,2,0,2,2,1,0,1,2,2,2,2,2,0,1,2,0,1,1,1,2,2,0,1],
   [1,0,0,0,1,0,1,0,1,1,2,2,0,2,2,2,2,1,2,2,1,1,2,2,1,1,1,1,2,0,2,1,1,0,1,0,1,0,1,0,1,2,0,0,2,1,1,0,1,0,1,0,2,2,2,1,1,1,2,2,0,1,2,2,0,0,0,0,0,2,0,1,1,1,1,0,0,2,2,2],
   [1,0,2,2,0,1,1,2,1,2,2,1,2,1,0,0,0,2,1,1,0,1,1,1,1,0,1,1,0,2,1,2,2,1,1,2,2,1,1,0,1,2,0,0,1,2,2,1,1,2,2,2,0,1,1,1,0,1,1,1,1,0,1,1,1,2,2,2,1,0,1,1,2,1,2,1,1,1,0,0,0],
   [1,1,0,0,2,0,1,1,1,1,0,2,1,0,2,2,2,0,2,1,1,2,2,2,1,1,2,2,1,2,1,2,1,0,1,2,0,1,1,2,2,2,1,2,1,2,1,0,1,2,1,1,0,2,2,1,1,2,2,2,1,2,0,0,2,0,0,1,0,2,1,1,1,1,0,2,2,0,2,0,1],
   [2,1,2,1,1,2,1,2,2,2,2,1,1,2,0,0,1,1,0,1,0,2,2,2,0,0,2,1,2,1,0,1,2,1,0,1,2,1,0,2,2,2,0,0,2,1,2,1,0,2,0,0,2,2,2,0,0,2,2,2,0,0,2,1,1,2,2,1,2,1,1,2,2,2,2,0,1,0,2,1,2],
   [1,2,0,1,2,0,0,1,2,2,2,1,0,1,0,2,2,2,2,2,1,1,2,2,1,0,1,2,1,1,1,1,1,0,0,0,0,1,1,1,2,2,1,0,2,2,0,0,0,0,0,0,2,2,1,1,0,1,2,2,1,0,2,0,0,0,0,0,1,1,0,1,2,2,2,0,2,2,2,2,0,1],
   [1,0,0,0,1,1,2,1,1,2,2,0,1,1,2,1,0,0,0,0,1,2,0,2,1,2,1,0,1,1,0,1,1,1,0,0,1,0,0,2,0,2,1,2,2,0,2,0,0,0,1,1,2,1,1,0,2,1,0,2,1,2,2,1,2,2,2,2,0,2,1,2,1,2,2,0,1,0,2,0,2,2,2],
   [1,0,2,2,1,0,2,0,2,1,2,1,0,0,1,0,0,2,2,2,2,1,1,2,1,2,1,0,0,2,2,2,2,2,1,0,1,0,1,0,1,2,1,2,1,2,1,0,0,0,1,2,2,2,2,2,1,1,0,2,1,2,2,0,2,0,0,0,1,0,1,0,0,1,2,0,2,0,2,0,1,0,0,0],
   [1,1,0,0,2,0,0,0,0,1,0,1,0,1,1,1,1,0,0,2,0,1,1,1,0,2,2,2,0,2,2,2,2,0,1,0,1,2,0,2,1,1,1,0,2,0,1,1,0,2,1,2,2,2,1,2,2,0,0,1,1,1,1,0,1,2,2,0,1,1,1,0,2,1,0,2,2,2,2,2,0,2,0,1],
   [2,1,2,1,1,2,2,2,2,1,2,0,0,2,2,2,2,0,0,0,0,2,2,2,2,0,0,2,0,1,2,2,1,2,0,1,0,0,1,1,1,2,2,2,1,1,0,2,1,0,2,2,2,2,1,0,1,2,2,1,2,2,2,1,0,2,2,1,2,2,2,1,0,1,2,0,0,0,0,1,0,2,1,2],
   [1,2,0,1,2,0,0,0,0,0,1,0,0,2,2,2,2,0,2,2,0,2,2,2,2,1,0,0,0,1,0,2,2,1,1,0,2,2,1,0,0,1,2,2,0,2,2,0,2,2,1,2,1,2,1,2,1,1,0,0,1,2,2,1,1,1,0,0,1,2,2,1,1,1,1,0,2,2,2,2,2,2,2,0,1]]

set_option maxRecDepth 8192 in
theorem shorter : Lychrel (b := 3) (by decide) (381698223879930462812214215217 : Nat) := by
  have h : Joins (value (row4.word [])) entrance := by decide +kernel
  exact entry (all_times (by decide) phase nextPhase valid 4 []) h

#print axioms shorter
theorem distinct : Distinct phase nextPhase := by decide +kernel

def tag (s : Letter) : Nat := if s = 0 then 0 else if s = 1 then 2 else 1
theorem readable : ReadOK row0 2 0 tag := by decide +kernel

theorem disjoint {x y : Code} {k l : Nat}
    (hx : x.head? ≠ some 0) (hy : y.head? ≠ some 0)
    (hk : k < 6) (hl : l < 6)
    (e : Merge (b := 3) (by decide) (value (row0.word (pad k x)))
      (value (row0.word (pad l y)))) : k = l ∧ x = y :=
  separates (by decide) phase nextPhase valid distinct (s:=6) (j:=2)
    (d:=0) (tag:=tag) readable returns hx hy hk hl e

#print axioms disjoint
#print axioms returns
end Ternary
#print axioms Ternary.every_code
#print axioms Ternary.arbitrarily_large
#print axioms Ternary.seed

namespace A

def row0 : Phase 6 :=
  ⟨⟨[1,3,3,4,3], [5,2,4,4,3]⟩,
   [0,4,4,0,0,1,1,1,4,0,1,0,2,4,5,3,5,5,0,3,1,5,4,3,5,3,1,0,0,3,3,1,0,0,2,4,1,1,0,0,5,2,5,2,2,0,1,1,5,1,1,0,4,2,1,5,2,3,5,2,4,5,5,0,1,4,3,0,5,1,4,2,5,5,1,4,5,2,4,0,1,2,1,0,0,4,5,3,2,0,0,0,4,2,1,0,0,1,5,3],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[0,3,3], [5,3,3]⟩ else
    ⟨[0,2,2,0], [5,5,2,2]⟩),
   1, 0, 1, 0, 0, false⟩

def row1 : Phase 6 :=
  ⟨⟨[5,2,2,1,2], [3,1,2,1,4]⟩,
   [4,3,5,0,0,2,3,5,4,0,1,3,0,4,3,4,0,0,2,4,2,4,1,3,3,5,0,5,3,1,5,0,0,4,0,5,2,0,5,5,2,2,2,5,1,1,3,5,5,2,2,5,5,3,2,1,5,3,2,1,5,0,0,2,0,0,3,1,0,5,1,3,0,0,5,4,3,1,3,1,4,3,0,5,4,4,3,5,2,1,0,4,5,3,2,0,1,0,3,4],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[4,1,2], [3,0,4]⟩ else
    ⟨[2,5,1,5], [0,1,4,3]⟩),
   6, 0, 0, 1, 0, false⟩

def row2 : Phase 6 :=
  ⟨⟨[1,3,3,4,3], [5,2,4,4,3]⟩,
   [0,3,0,5,1,0,5,1,5,2,0,3,0,0,2,2,2,5,1,0,2,4,1,3,1,2,4,1,0,0,3,4,0,2,1,0,5,4,1,0,4,3,5,0,4,2,4,1,5,4,4,5,5,5,0,3,3,4,5,4,4,4,5,0,4,5,1,1,1,1,4,3,0,5,1,5,2,0,3,1,4,2,5,1,0,3,2,1,5,5,2,1,3,5,0,4,0,2,0,1,2],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[0,2,2], [5,2,2]⟩ else
    ⟨[0,0,3,3], [5,3,3,5]⟩),
   1, 0, 1, 0, 0, false⟩

def row3 : Phase 6 :=
  ⟨⟨[5,2,2,1,2], [3,1,2,1,4]⟩,
   [2,4,1,1,1,5,0,1,2,3,3,2,5,1,4,5,3,1,0,3,0,5,4,3,4,2,0,0,0,4,1,5,1,3,3,0,3,5,0,5,3,2,4,5,1,5,5,1,5,4,3,4,5,0,5,0,1,5,5,2,2,5,0,5,3,5,2,3,2,0,1,3,1,1,0,1,3,3,5,0,0,3,1,0,2,5,4,2,0,2,2,4,3,0,5,4,2,1,0,4,3],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[2,5,1], [1,4,3]⟩ else
    ⟨[5,4,1,2], [3,0,4,0]⟩),
   1, 0, 0, 1, 5, true⟩

def row4 : Phase 6 :=
  ⟨⟨[1,3,3,4,3], [5,2,4,4,3]⟩,
   [0,2,1,2,4,3,5,2,0,1,5,4,5,4,3,4,5,1,2,0,1,0,4,1,1,3,0,1,2,1,2,5,4,1,0,0,1,4,1,4,5,5,4,4,3,0,4,2,5,3,1,3,4,2,4,5,3,5,3,5,0,4,1,5,1,0,0,0,3,5,3,1,1,1,0,4,2,1,3,5,1,0,1,2,0,5,2,3,5,5,0,1,5,2,0,3,3,2,2,2],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[0,3,3], [5,3,3]⟩ else
    ⟨[0,2,2,0], [5,5,2,2]⟩),
   1, 0, 1, 0, 0, false⟩

def row5 : Phase 6 :=
  ⟨⟨[5,2,2,1,2], [3,1,2,1,4]⟩,
   [2,4,4,0,1,4,2,1,1,2,5,4,3,1,2,5,1,2,2,2,0,3,5,3,5,3,1,2,3,5,2,2,4,1,0,2,0,5,5,5,5,3,4,2,2,5,1,1,2,4,5,3,1,0,5,3,2,4,3,4,5,0,0,0,1,0,1,5,3,1,4,3,2,1,3,5,3,5,4,0,1,2,3,1,5,3,1,3,4,4,1,2,2,1,4,1,5,3,4,3],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[4,1,2], [3,0,4]⟩ else
    ⟨[2,5,1,5], [0,1,4,3]⟩),
   6, 0, 0, 1, 0, false⟩

def row6 : Phase 6 :=
  ⟨⟨[1,3,3,4,3], [5,2,4,4,3]⟩,
   [0,0,3,1,5,3,2,3,3,3,4,4,3,0,3,0,4,2,5,4,3,1,2,5,1,5,0,2,5,1,3,4,0,3,2,0,3,1,0,0,5,4,1,2,5,0,4,1,3,0,4,3,5,2,2,4,5,5,3,1,4,4,5,5,0,3,0,3,3,5,4,4,0,4,3,1,5,1,5,1,0,3,4,5,3,4,5,3,1,3,3,3,3,3,4,2,3,0,2,2,5],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[0,2,2], [5,2,2]⟩ else
    ⟨[0,0,3,3], [5,3,3,5]⟩),
   1, 0, 1, 0, 0, false⟩

def row7 : Phase 6 :=
  ⟨⟨[5,2,2,1,2], [3,1,2,1,4]⟩,
   [5,2,5,2,3,0,1,1,1,1,2,1,4,4,2,5,2,2,4,1,3,3,2,1,1,0,4,1,0,0,2,3,4,0,2,3,4,0,5,5,3,5,5,2,4,5,0,4,2,4,2,4,2,4,0,5,5,1,5,0,3,5,0,0,3,3,3,0,4,4,2,0,0,0,4,1,1,1,1,2,4,2,4,2,1,5,2,3,5,2,2,1,1,1,1,0,2,1,5,3,0],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[2,5,1], [1,4,3]⟩ else
    ⟨[5,4,1,2], [3,0,4,0]⟩),
   1, 0, 0, 1, 5, true⟩

def row8 : Phase 6 :=
  ⟨⟨[1,3,3,4,3], [5,2,4,4,3]⟩,
   [0,0,4,3,5,0,2,2,2,2,4,4,4,1,5,4,3,5,2,4,1,5,3,2,2,2,2,1,0,0,5,2,2,1,0,1,1,1,0,5,1,0,4,4,4,4,1,2,5,2,5,2,5,2,1,5,3,4,5,0,1,4,5,1,2,0,5,1,3,1,4,0,0,2,2,1,2,2,4,0,1,4,2,4,4,4,5,2,3,3,4,2,2,2,2,0,5,4,4,5],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[0,3,3], [5,3,3]⟩ else
    ⟨[0,2,2,0], [5,5,2,2]⟩),
   1, 0, 1, 0, 0, false⟩

def row9 : Phase 6 :=
  ⟨⟨[5,2,2,1,2], [3,1,2,1,4]⟩,
   [5,5,3,2,5,2,4,4,5,1,2,2,1,1,4,3,2,2,0,5,2,3,5,4,3,4,4,1,0,5,0,5,4,0,0,3,3,0,5,0,2,0,3,2,3,5,4,2,2,2,2,2,1,4,0,4,2,2,5,2,0,5,0,2,3,1,0,4,0,0,4,0,1,4,4,3,5,0,3,2,0,1,2,2,3,4,1,1,2,2,0,4,4,4,3,0,3,2,5,0],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[4,1,2], [3,0,4]⟩ else
    ⟨[2,5,1,5], [0,1,4,3]⟩),
   6, 0, 0, 1, 0, false⟩

def row10 : Phase 6 :=
  ⟨⟨[1,3,3,4,3], [5,2,4,4,3]⟩,
   [0,0,5,0,0,0,0,3,3,3,1,4,4,2,3,3,0,4,4,1,5,5,1,0,4,1,3,2,2,1,3,1,0,2,0,2,0,5,1,4,0,4,5,5,5,2,0,2,3,4,4,4,4,4,3,0,1,4,5,5,4,1,4,1,0,0,1,1,2,5,1,3,0,3,3,3,1,4,0,0,4,5,1,4,5,1,2,2,2,4,4,2,4,3,3,0,0,0,0,4,5],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[0,2,2], [5,2,2]⟩ else
    ⟨[0,0,3,3], [5,3,3,5]⟩),
   1, 0, 1, 0, 0, false⟩

def row11 : Phase 6 :=
  ⟨⟨[5,2,2,1,2], [3,1,2,1,4]⟩,
   [5,4,5,0,0,0,4,1,2,0,0,3,0,4,5,5,0,3,0,1,3,5,1,4,5,5,0,5,2,4,5,0,2,3,1,2,1,0,5,5,5,4,5,4,0,2,4,1,2,3,3,3,2,0,3,3,1,4,5,3,5,0,0,0,0,2,1,3,3,0,4,4,3,0,0,4,5,4,2,0,4,1,0,2,5,4,5,5,1,3,0,0,2,0,3,0,0,0,5,5,0],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[2,5,1], [1,4,3]⟩ else
    ⟨[5,4,1,2], [3,0,4,0]⟩),
   1, 0, 0, 1, 5, true⟩

def phase (i : Fin 12) : Phase 6 :=
  if i.val = 0 then row0 else
  if i.val = 1 then row1 else
  if i.val = 2 then row2 else
  if i.val = 3 then row3 else
  if i.val = 4 then row4 else
  if i.val = 5 then row5 else
  if i.val = 6 then row6 else
  if i.val = 7 then row7 else
  if i.val = 8 then row8 else
  if i.val = 9 then row9 else
  if i.val = 10 then row10 else
  row11

def nextPhase (i : Fin 12) := i + 1

theorem valid : ∀ i, Valid (phase i) (phase (nextPhase i)) := by decide +kernel

theorem every_code (w : Code) : Lychrel (b := 6) (by decide) (value (row0.word w)) :=
  all_times (by decide) phase nextPhase valid 0 w

theorem arbitrarily_large (n : Nat) : ∃ m, n < m ∧ Lychrel (b := 6) (by decide) m :=
  unbounded (by decide) phase nextPhase valid 0 (by decide) n

set_option maxRecDepth 8192 in
theorem seed : Lychrel (b := 6) (by decide) (10562406153626495231675202857449647301439333323137209029556334995196586095043624230795 : Nat) :=
  every_code []

theorem returns (w : Code) :
    iterate (b := 6) (by decide) (value (row0.word w)) 12 =
      value (row0.word (List.replicate 3 0 ++ w)) :=
  trajectory (by decide) phase nextPhase valid 12 0 w

theorem distinct : Distinct phase nextPhase := by decide +kernel

def tag (s : Letter) : Nat := if s = 0 then 0 else if s = 1 then 3 else 2
theorem readable : ReadOK row0 1 0 tag := by decide +kernel

theorem disjoint {x y : Code} {k l : Nat}
    (hx : x.head? ≠ some 0) (hy : y.head? ≠ some 0)
    (hk : k < 3) (hl : l < 3)
    (e : Merge (b := 6) (by decide) (value (row0.word (pad k x)))
      (value (row0.word (pad l y)))) : k = l ∧ x = y :=
  separates (by decide) phase nextPhase valid distinct (s:=3) (j:=1)
    (d:=0) (tag:=tag) readable returns hx hy hk hl e

#print axioms disjoint
#print axioms returns
end A
#print axioms A.every_code
#print axioms A.arbitrarily_large
#print axioms A.seed

namespace B

def row0 : Phase 6 :=
  ⟨⟨[1,3,3,5,3,5], [0,0,3,4,4,3]⟩,
   [5,1,1,5,5,4,4,4,1,5,4,5,3,1,0,2,0,0,5,2,4,0,1,2,0,2,4,5,5,2,2,4,5,5,3,1,4,4,5,5,0,3,0,3,3,5,4,4,0,4,4,5,1,3,4,0,3,2,0,3,1,0,0,5,4,1,2,5,0,4,1,3,0,0,4,1,0,3,1,5,4,3,4,5,5,1,0,2,3,5,5,5,1,3,4,5,5,4,0,2],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[5,2,2], [0,2,2]⟩ else
    ⟨[5,3,3,5], [0,0,3,3]⟩),
   1, 0, 0, 1, 0, false⟩

def row1 : Phase 6 :=
  ⟨⟨[5,2,2,2,4,0], [5,4,3,2,1,4]⟩,
   [1,2,0,5,5,3,2,0,1,5,4,2,5,1,2,1,5,5,3,1,3,1,4,2,2,0,5,0,2,4,0,5,5,1,5,0,3,5,0,0,3,3,3,0,4,4,2,0,0,3,3,0,0,2,3,4,0,2,3,4,0,5,5,3,5,5,2,4,5,0,4,2,5,5,0,1,2,4,2,4,1,2,5,0,1,1,2,0,3,4,5,1,0,2,3,5,4,5,2,1],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[1,4,3], [2,5,1]⟩ else
    ⟨[3,0,4,0], [5,4,1,2]⟩),
   6, 5, 1, 0, 0, false⟩

def row2 : Phase 6 :=
  ⟨⟨[1,3,3,5,0,2], [0,2,5,4,4,3]⟩,
   [5,2,5,0,4,5,0,4,0,3,5,2,5,5,3,3,3,0,4,5,3,1,4,2,4,3,1,4,5,5,2,1,5,3,4,5,0,1,4,5,1,2,0,5,1,3,1,4,0,1,1,0,0,0,5,2,2,1,0,1,1,1,0,5,1,0,4,4,4,4,1,2,5,0,4,0,3,5,2,4,1,3,0,4,5,2,3,4,0,0,3,4,2,0,5,1,5,3,5,4,3],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[5,3,3], [0,3,3]⟩ else
    ⟨[5,5,2,2], [0,2,2,0]⟩),
   1, 0, 0, 1, 0, false⟩

def row3 : Phase 6 :=
  ⟨⟨[5,2,2,4,2,3], [2,3,5,2,1,4]⟩,
   [3,1,4,4,4,0,5,4,3,2,2,3,0,4,1,0,2,4,5,2,5,0,1,2,1,3,5,5,5,1,4,0,4,2,2,5,2,0,5,0,2,3,1,0,4,0,0,4,0,1,2,1,0,5,0,5,4,0,0,3,3,0,5,0,2,0,3,2,3,5,4,2,4,4,5,4,2,2,0,5,5,2,4,5,3,0,1,3,5,3,3,1,2,5,0,1,3,4,5,1,2],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[3,0,4], [4,1,2]⟩ else
    ⟨[0,1,4,3], [2,5,1,5]⟩),
   1, 0, 1, 0, 0, true⟩

def row4 : Phase 6 :=
  ⟨⟨[1,3,3,5,3,5], [0,0,3,4,4,3]⟩,
   [5,3,4,3,1,2,0,3,5,4,0,1,0,1,2,1,0,4,3,5,4,5,1,4,4,2,5,4,3,4,3,0,1,4,5,5,4,1,4,1,0,0,1,1,2,5,1,3,0,2,4,2,1,3,1,0,2,0,2,0,5,1,4,0,4,5,5,5,2,0,2,4,4,4,5,1,3,4,2,0,4,5,4,3,5,0,3,2,0,0,5,4,0,3,5,2,2,3,3,3],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[5,2,2], [0,2,2]⟩ else
    ⟨[5,3,3,5], [0,0,3,3]⟩),
   1, 0, 0, 1, 0, false⟩

def row5 : Phase 6 :=
  ⟨⟨[5,2,2,2,4,0], [5,4,3,2,1,4]⟩,
   [3,1,1,5,4,1,3,4,4,3,0,1,2,4,3,0,4,3,3,3,5,2,0,2,0,2,4,3,2,0,3,3,1,4,5,3,5,0,0,0,0,2,1,3,3,0,4,4,3,1,0,2,4,5,0,2,3,1,2,1,0,5,5,5,4,5,4,0,2,4,1,2,3,4,2,0,2,0,1,5,4,3,2,4,0,2,4,2,1,1,4,3,3,4,1,4,0,2,1,2],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[1,4,3], [2,5,1]⟩ else
    ⟨[3,0,4,0], [5,4,1,2]⟩),
   6, 5, 1, 0, 0, false⟩

def row6 : Phase 6 :=
  ⟨⟨[1,3,3,5,0,2], [0,2,5,4,4,3]⟩,
   [5,5,2,4,0,2,3,2,2,2,1,1,2,5,2,5,1,3,0,1,2,4,3,0,4,0,5,3,0,4,2,1,5,2,3,5,2,4,5,5,0,1,4,3,0,5,1,4,2,5,1,2,0,3,3,1,0,0,2,4,1,1,0,0,5,2,5,2,2,0,1,1,5,1,2,4,0,4,0,4,5,2,1,0,2,1,0,2,4,2,2,2,2,2,1,3,2,5,3,3,0],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[5,3,3], [0,3,3]⟩ else
    ⟨[5,5,2,2], [0,2,2,0]⟩),
   1, 0, 0, 1, 0, false⟩

def row7 : Phase 6 :=
  ⟨⟨[5,2,2,4,2,3], [2,3,5,2,1,4]⟩,
   [0,3,0,3,2,5,4,4,4,4,3,4,1,1,3,0,3,3,1,4,2,2,3,4,4,5,1,4,5,5,3,2,1,5,3,2,1,5,0,0,2,0,0,3,1,0,5,1,3,1,3,1,3,1,5,0,0,4,0,5,2,0,5,5,2,2,2,5,1,1,3,5,5,5,1,4,4,4,4,3,1,3,1,3,4,0,3,2,0,3,3,4,4,4,4,5,3,4,0,2,5],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[3,0,4], [4,1,2]⟩ else
    ⟨[0,1,4,3], [2,5,1,5]⟩),
   1, 0, 1, 0, 0, true⟩

def row8 : Phase 6 :=
  ⟨⟨[1,3,3,5,3,5], [0,0,3,4,4,3]⟩,
   [5,5,1,2,0,5,3,3,3,3,1,1,1,4,0,1,2,0,3,1,4,0,2,3,3,3,3,4,5,5,0,3,3,4,5,4,4,4,5,0,4,5,1,1,1,1,4,3,0,3,0,3,0,3,4,0,2,1,0,5,4,1,0,4,3,5,0,4,2,4,1,5,5,3,3,4,3,3,1,5,4,1,3,1,1,1,0,3,2,2,1,3,3,3,3,5,0,1,1,0],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[5,2,2], [0,2,2]⟩ else
    ⟨[5,3,3,5], [0,0,3,3]⟩),
   1, 0, 0, 1, 0, false⟩

def row9 : Phase 6 :=
  ⟨⟨[5,2,2,2,4,0], [5,4,3,2,1,4]⟩,
   [0,0,2,3,0,3,1,1,0,4,3,3,4,4,1,2,3,3,5,0,3,2,0,1,2,1,1,4,5,0,5,0,1,5,5,2,2,5,0,5,3,5,2,3,2,0,1,3,3,3,3,3,4,1,5,1,3,3,0,3,5,0,5,3,2,4,5,1,5,5,1,5,4,1,1,2,0,5,2,3,5,4,3,3,2,1,4,4,3,3,5,1,1,1,2,5,2,3,0,5],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[1,4,3], [2,5,1]⟩ else
    ⟨[3,0,4,0], [5,4,1,2]⟩),
   6, 5, 1, 0, 0, false⟩

def row10 : Phase 6 :=
  ⟨⟨[1,3,3,5,0,2], [0,2,5,4,4,3]⟩,
   [5,5,0,5,5,5,5,2,2,2,4,1,1,3,2,2,5,1,1,4,0,0,4,5,1,4,2,3,3,4,2,4,5,3,5,3,5,0,4,1,5,1,0,0,0,3,5,3,2,1,1,1,1,1,2,5,4,1,0,0,1,4,1,4,5,5,4,4,3,0,4,2,5,2,2,2,4,1,5,5,1,0,4,1,0,4,3,3,3,1,1,3,1,2,2,5,5,5,5,1,0],
   (fun j => if j = 0 then ⟨[5], [0]⟩ else
    if j = 1 then ⟨[5,3,3], [0,3,3]⟩ else
    ⟨[5,5,2,2], [0,2,2,0]⟩),
   1, 0, 0, 1, 0, false⟩

def row11 : Phase 6 :=
  ⟨⟨[5,2,2,4,2,3], [2,3,5,2,1,4]⟩,
   [0,1,0,5,5,5,1,4,3,5,5,2,5,1,0,0,5,2,5,4,2,0,4,1,0,0,5,0,3,1,0,5,3,2,4,3,4,5,0,0,0,1,0,1,5,3,1,4,3,2,2,2,3,5,2,2,4,1,0,2,0,5,5,5,5,3,4,2,2,5,1,1,2,5,5,1,0,1,3,5,1,4,5,3,0,1,0,0,4,2,5,5,3,5,2,5,5,5,0,0,5],
   (fun j => if j = 0 then ⟨[0], [5]⟩ else
    if j = 1 then ⟨[3,0,4], [4,1,2]⟩ else
    ⟨[0,1,4,3], [2,5,1,5]⟩),
   1, 0, 1, 0, 0, true⟩

def phase (i : Fin 12) : Phase 6 :=
  if i.val = 0 then row0 else
  if i.val = 1 then row1 else
  if i.val = 2 then row2 else
  if i.val = 3 then row3 else
  if i.val = 4 then row4 else
  if i.val = 5 then row5 else
  if i.val = 6 then row6 else
  if i.val = 7 then row7 else
  if i.val = 8 then row8 else
  if i.val = 9 then row9 else
  if i.val = 10 then row10 else
  row11

def nextPhase (i : Fin 12) := i + 1

theorem valid : ∀ i, Valid (phase i) (phase (nextPhase i)) := by decide +kernel

theorem every_code (w : Code) : Lychrel (b := 6) (by decide) (value (row0.word w)) :=
  all_times (by decide) phase nextPhase valid 0 w

theorem arbitrarily_large (n : Nat) : ∃ m, n < m ∧ Lychrel (b := 6) (by decide) m :=
  unbounded (by decide) phase nextPhase valid 0 (by decide) n

set_option maxRecDepth 8192 in
theorem seed : Lychrel (b := 6) (by decide) (381499168900832831713743391075864131317711358731459879216246480879360583174993850316211 : Nat) :=
  every_code []

theorem returns (w : Code) :
    iterate (b := 6) (by decide) (value (row0.word w)) 12 =
      value (row0.word (List.replicate 3 0 ++ w)) :=
  trajectory (by decide) phase nextPhase valid 12 0 w

theorem distinct : Distinct phase nextPhase := by decide +kernel

def tag (s : Letter) : Nat := if s = 0 then 5 else if s = 1 then 2 else 3
theorem readable : ReadOK row0 1 5 tag := by decide +kernel

theorem disjoint {x y : Code} {k l : Nat}
    (hx : x.head? ≠ some 0) (hy : y.head? ≠ some 0)
    (hk : k < 3) (hl : l < 3)
    (e : Merge (b := 6) (by decide) (value (row0.word (pad k x)))
      (value (row0.word (pad l y)))) : k = l ∧ x = y :=
  separates (by decide) phase nextPhase valid distinct (s:=3) (j:=1)
    (d:=5) (tag:=tag) readable returns hx hy hk hl e

#print axioms disjoint
#print axioms returns
end B
#print axioms B.every_code
#print axioms B.arbitrarily_large
#print axioms B.seed


theorem different_shells (x y : Code) :
    ¬Merge (b := 6) (by decide) (value (A.row0.word x)) (value (B.row0.word y)) := by
  intro merged
  let f := fun w => value ((A.phase 0).word w)
  let g := fun w => value ((B.phase 0).word w)
  obtain ⟨m,n,t,_,eq⟩ := align (b:=6) (hb:=by decide) (f:=f) (g:=g) (p:=12) (s:=3)
    (x:=x) (y:=y) (k:=0) (l:=0) (by decide) A.returns B.returns merged
  unfold f g at eq
  rw [trajectory (by decide) B.phase B.nextPhase B.valid] at eq
  have check : ∀ i, ¬LooksSame (A.phase 0) (B.phase i) := by decide +kernel
  exact check _ (necessary (by decide) (A.valid 0) (B.valid _) (A.distinct 0).1
    (B.distinct _).1 eq)

#print axioms different_shells

end Coded
