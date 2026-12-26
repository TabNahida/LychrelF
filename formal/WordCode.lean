import ReturnCensus

/-!
A four-digit word may repeat at the center. Count its copies separately
from the number of overflows. A return adds one copy. Binary labels index
two optional closed walks, with arbitrarily many visits to their common cut.
-/
namespace WordCode
open Coded
open ReturnCode (Bits letters size Apart)
open ReturnCensus (keys Key cost total member nodup)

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

def copies (w : Word b) : Nat → Word b
  | 0 => []
  | n+1 => copies w n ++ w

@[simp] theorem copies_len (w : Word b) (n : Nat) :
    (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul]

theorem copies_add (w : Word b) (n m : Nat) :
    copies w (n+m) = copies w n ++ copies w m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.add_succ,copies,ih,copies,List.append_assoc]

theorem copies_rev (w : Word b) (n : Nat) :
    (copies w n).reverse = copies w.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.reverse_append,ih,Nat.add_comm n 1,copies_add]
    rfl

private theorem rep (w : Word b) (h : w.length = 4) :
    Aff (b^4) (fun k => value (copies w k)) := by
  intro k
  change value (copies w (k+1)) + b^4 * value [] =
    b^4 * value (copies w k) + value w
  rw [copies,value_append,h,show value ([] : Word b) = 0 by rfl]
  simp [Nat.mul_comm]

private theorem power (c : Nat) : Aff (b^4) (fun k => b ^ (k*4+c)) := by
  intro k
  dsimp only
  rw [Nat.succ_mul,Nat.add_right_comm,Nat.pow_add,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
      Nat.pow_add b 4 c]
  simp only [Nat.mul_comm (b^4)]

private theorem sandwich (x y w : Word b) (h : w.length = 4) :
    Aff (b^4) (fun k => value (x ++ (copies w k ++ y))) := by
  simp only [value_append,List.length_append,copies_len,h,Nat.mul_comm (value x)]
  exact plus (times (power y.length) (value x)) (plus (times (rep w h) _) (constant _))

structure Frame (b : Nat) where
  outer : Pair b
  zero : Pair b
  one : Pair b
  inner : Pair b
  motif : {w : Word b // w.length = 4}
  bump : Nat
  gain : Nat
  u : Nat
  v : Nat
  f : Nat

def Frame.phase (a : Frame b) (k : Nat) : Phase b :=
  ⟨a.outer, a.inner.wrap (copies a.motif.val k),
    fun s => if s = 0 then a.zero else a.one, b ^ a.gain, a.u, a.v, a.f, 0, false⟩

def Link (a c : Frame b) : Prop :=
  Valid (a.phase 0) (c.phase a.bump) ∧
  Fits (a.phase 1) (c.phase (1+a.bump)) (a.phase 1).core (c.phase (1+a.bump)).core

instance (a c : Frame b) : Decidable (Link a c) := by
  unfold Link Fits
  infer_instance

private theorem powCore (a : Frame b) (e : Nat) :
    Aff (b^4) (fun k => b ^ (a.phase (k+e)).core.length) := by
  simp only [Frame.phase, Pair.wrap, List.length_append, copies_len,a.motif.property,Nat.add_mul]
  simp only [Nat.add_comm a.inner.l.length]
  simpa only [Nat.add_assoc] using
    (power (b := b) (e*4 + a.inner.r.length + a.inner.l.length))

private theorem affCore (a : Frame b) (e : Nat) :
    Aff (b^4) (fun k => value (a.phase (k+e)).core) := by
  simp only [Frame.phase, Pair.wrap,copies_add,List.append_assoc]
  exact sandwich _ _ _ a.motif.property

private theorem affSum (a : Frame b) :
    Aff (b^4) (fun k => mirrorSum (a.phase k).core) := by
  apply plus (affCore a 0)
  simp only [Frame.phase,Pair.wrap,List.reverse_append,copies_rev,List.append_assoc]
  exact sandwich _ _ _ (by rw [List.length_reverse,a.motif.property])

theorem valid {a c : Frame b} (ok : Link a c) (k : Nat) :
    Valid (a.phase k) (c.phase (k+a.bump)) := by
  refine ⟨⟨?_,?_⟩,ok.1.2⟩
  · exact determined (times (powCore a 0) (b ^ a.gain))
      (times (powCore c a.bump) 1) (by simp only [Nat.zero_add]; exact ok.1.1.1) ok.2.1 k
  · have l : Aff (b^4) (fun k => mirrorSum (a.phase k).core +
        a.u * b ^ (a.phase k).core.length + a.v) := by
      simp only [Nat.mul_comm a.u]
      exact plus (plus (affSum a) (times (powCore a 0) _)) (constant _)
    have r : Aff (b^4) (fun k => value (c.phase (k+a.bump)).core * 1 +
        a.f * b ^ (a.phase k).core.length + 0) := by
      simp only [Nat.mul_comm a.f]
      exact plus (plus (times (affCore c a.bump) _) (times (powCore a 0) _)) (constant _)
    exact determined l r (by simp only [Nat.zero_add]; exact ok.1.1.2) ok.2.2 k

def Frame.block (a : Frame b) (t : Bool) := if t then a.one else a.zero

def Frame.num (a : Frame b) (k : Nat) (w : Bits) : Nat :=
  value ((a.phase k).word (letters w))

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
      a.inner.wrap (copies a.motif.val i) := rfl
  induction x generalizing y with
  | nil =>
    rw [empty] at eq
    cases y with
    | nil =>
      rw [empty] at eq
      have hlen := congrArg List.length (unwrap eq)
      simp only [copies_len,a.motif.property] at hlen
      exact ⟨rfl, by omega⟩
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
    (i+1,s+(a i).bump)

def Cycle (a : Fin p → Frame b) : Prop :=
  (∀ i, Link (a i) (a (i+1))) ∧ after a p = (0,1)

instance (a : Fin p → Frame b) : Decidable (Cycle a) := by unfold Cycle; infer_instance

def CodeOK (a : Fin p → Frame b) : Prop :=
  Readable (a 0) ∧ (∀ i : Fin p, i.val ≠ 0 → Apart (a 0).outer.l (a (after a i.val).1).outer.l)

instance (a : Fin p → Frame b) : Decidable (CodeOK a) := by unfold CodeOK; infer_instance

variable {a z : Fin p → Frame b}

theorem advance (hb : 1 < b) (ok : Cycle a) (x : Bits) (k t : Nat) :
    iterate hb ((a 0).num k x) t =
    (a (after a t).1).num (k+(after a t).2) x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_sum,ih,iterate,iterate,Frame.num,
        add_word hb (valid (ok.1 _) _)]
    simp only [Frame.num,after, Nat.add_assoc]
    rfl

theorem avoids (hb : 1 < b) (ok : Cycle a) (x : Bits) (k : Nat) :
    Lychrel hb ((a 0).num k x) := by
  refine ⟨(word_safe hb (valid (ok.1 0) k) (letters x)).1, ?_⟩
  intro t
  rw [advance hb ok]
  exact (word_safe hb (valid (ok.1 _) _) _).2

theorem cycle_step (hb : 1 < b) (ok : Cycle a) (x : Bits) (k : Nat) :
    iterate hb ((a 0).num k x) p = (a 0).num (k+1) x := by
  rw [advance hb ok,ok.2]

theorem many (hb : 1 < b) (ok : Cycle a) (x : Bits) (k m : Nat) :
    iterate hb ((a 0).num k x) (p*m) = (a 0).num (k+m) x := by
  induction m with
  | zero => simp [iterate]
  | succ m ih => rw [Nat.mul_succ,iterate_sum,ih,cycle_step hb ok,Nat.add_assoc]

private theorem aligned (hb : 1 < b) (ok : Cycle a) (other : Cycle z)
    {x y : Bits} {k l : Nat}
    (meet : Merge hb ((a 0).num k x) ((z 0).num l y)) :
    ∃ (i : Fin p) (n m : Nat),
      ((a 0).phase n).word (letters x) =
      ((z (after z i.val).1).phase m).word (letters y) := by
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
      many hb ok, many hb other, advance hb other] at eq
  have same := same_word hb (valid (ok.1 0) (k+u))
    (valid (other.1 (after z i.val).1) (l+m+(after z i.val).2)) (x := letters x) (y := letters y) eq
  exact ⟨i, k+u, l+m+(after z i.val).2, same⟩

def Separate (a z : Fin p → Frame b) : Prop :=
  ∀ i, Apart (a 0).outer.l (z i).outer.l

instance (a z : Fin p → Frame b) : Decidable (Separate a z) := by unfold Separate; infer_instance

theorem disjoint (hb : 1 < b) (ok : Cycle a) (other : Cycle z)
    (apart : Separate a z) (x y : Bits) (k l : Nat) :
    ¬ Merge hb ((a 0).num k x) ((z 0).num l y) := by
  intro meet
  obtain ⟨i,n,m,e⟩ := aligned hb ok other meet
  exact noMatch (apart _) _ _ e

theorem exact_merge (hb : 1 < b) (ok : Cycle a) (code : CodeOK a)
    (x y : Bits) (k l : Nat) :
    Merge hb ((a 0).num k x) ((a 0).num l y) ↔ x = y := by
  constructor
  · intro meet
    obtain ⟨i,n,m,e⟩ := aligned hb ok ok meet
    have zero : i.val = 0 := by
      apply Classical.byContradiction; intro ne
      exact noMatch (code.2 i ne) _ _ e
    rw [zero,after] at e
    exact (read code.1 (x := x) (y := y) (k := n) (l := m) (unwrap e)).1
  · rintro rfl
    exact ⟨p*l,p*k,by rw [many hb ok,many hb ok,Nat.add_comm k]⟩

def width (r : Frame b) := size r.outer + size r.inner

-- The frames already absorb the residue of the current length modulo four.
def Shape (a : Fin p → Frame b) (d u v : Nat) : Prop :=
  0 < u ∧ 0 < v ∧
  (∀ i, d ≤ width (a i) ∧ size (a i).zero = u ∧ size (a i).one = v) ∧
  ∀ s : Fin 4, ∃ i : Fin p,
    width (a (after a i.val).1) = d + s.val ∧ (after a i.val).2 = 0

instance (a : Fin p → Frame b) (d u v : Nat) : Decidable (Shape a d u v) := by
  unfold Shape
  infer_instance

variable {d u v : Nat}

private theorem inside (r : Frame b) (hu : size r.zero = u) (hv : size r.one = v)
    (w : Bits) (k : Nat) :
    ((r.phase k).middle (letters w)).length = size r.inner + cost u v w + k * 4 := by
  induction w with
  | nil => simp [Frame.phase,letters,Phase.middle,Pair.wrap,size,cost,r.motif.property]; omega
  | cons t w ih =>
    have step : (r.phase k).middle (letters (t :: w)) =
        (r.block t).wrap ((r.phase k).middle (letters w)) := by cases t <;> rfl
    rw [step,Pair.wrap,List.length_append,List.length_append,ih]
    cases t <;> simp [Frame.block,cost] <;> unfold size at * <;> omega

def term (hb : 1 < b) (a : Fin p → Frame b) (w : Bits) (k t : Nat) :=
  iterate hb ((a 0).num k w) t

theorem dimensions (hb : 1 < b) (ok : Cycle a) (s : Shape a d u v)
    (w : Bits) (k t : Nat) :
    (digits hb (term hb a w k t)).length =
    width (a (after a t).1) + cost u v w + (k + (after a t).2) * 4 := by
  let i := (after a t).1
  have h := (valid (ok.1 i) (k+(after a t).2)).2.2.2.2.2.1
  have pos : 0 < lead (((a i).phase (k+(after a t).2)).word (letters w)) := lead_append _ _ h
  obtain ⟨_,hu,hv⟩ := s.2.2.1 i
  rw [term,advance hb ok,Frame.num,(correct hb _ pos).2,List.length_reverse,
      Phase.word,Pair.wrap,List.length_append,List.length_append,inside _ hu hv]
  simp only [width,size,Frame.phase]
  dsimp [i]
  omega

theorem merge (hb : 1 < b) (ok : Cycle a) (code : CodeOK a) (x y : Bits) (k l t r : Nat) :
    Merge hb (term hb a x k t) (term hb a y l r) ↔ x = y := by
  rw [← exact_merge hb ok code]
  unfold Merge term
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨t+i,r+j,by rw [iterate_sum,iterate_sum hb _ r,e]⟩
  · rintro ⟨i,j,e⟩
    refine ⟨i+r,j+t,?_⟩
    rw [← iterate_sum,← iterate_sum,show t+(i+r)=i+(t+r) by omega,
        show r+(j+t)=j+(t+r) by omega,iterate_sum hb _ i,iterate_sum hb _ j,e]

private theorem safe (hb : 1 < b) (ok : Cycle a) (w : Bits) (k t : Nat) :
    Lychrel hb (term hb a w k t) := by
  have h := avoids hb ok w k
  refine ⟨?_,fun r => by rw [term,← iterate_sum]; exact h.2 _⟩
  have ne := h.2 t
  unfold term
  apply Classical.byContradiction; intro bad
  rw [show iterate hb ((a 0).num k w) t = 0 by omega] at ne
  simp [digits] at ne

/-- Every class is represented and no two representatives merge.
The last quantifier covers every forward iterate, at any time. -/
def Census (hb : 1 < b) (a : Fin p → Frame b) (d u v : Nat) :=
  ∀ n : Nat, ∃ f : Fin (total u v 1 n) → Nat,
    (∀ i, Lychrel hb (f i) ∧ (digits hb (f i)).length = d+n ∧
      ∃ w k t, f i = term hb a w k t) ∧
    (∀ i j, Merge hb (f i) (f j) → i = j) ∧
    (∀ w k t, (digits hb (term hb a w k t)).length = d+n →
      ∃ i, Merge hb (term hb a w k t) (f i))

theorem census (hb : 1 < b) (ok : Cycle a) (code : CodeOK a) (s : Shape a d u v) :
    Census hb a d u v := by
  intro n
  let id : Fin (total u v 1 n) → Key := (keys u v 1 n).get
  have bounds (i) :
      (id i).2 < 1 ∧ cost u v (id i).1 + (id i).2 ≤ n :=
    (member s.1 s.2.1).mp (List.get_mem _ i)
  have injective : Function.Injective id := by
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|e|gt
    · exact (List.pairwise_iff_getElem.mp (nodup u v 1 n) _ _ i.isLt j.isLt lt eq).elim
    · exact e
    · exact (List.pairwise_iff_getElem.mp (nodup u v 1 n) _ _ j.isLt i.isLt gt eq.symm).elim
  let left (i) := n - cost u v (id i).1
  let residue (i) : Fin 4 := ⟨left i % 4, Nat.mod_lt _ (by decide)⟩
  let time (i) := (Classical.choose (s.2.2.2 (residue i))).val
  refine ⟨fun i => term hb a (id i).1 (left i / 4) (time i),?_,?_,?_⟩
  · intro i
    refine ⟨safe hb ok _ _ _,?_,_,_,_,rfl⟩
    obtain ⟨offset,h⟩ := Classical.choose_spec (s.2.2.2 (residue i))
    rw [dimensions hb ok s]
    unfold time
    rw [offset,h]
    have := (bounds i).2
    simp only [residue,left]
    omega
  · intro i j eq
    apply injective
    have hi := (bounds i).1
    have hj := (bounds j).1
    exact Prod.ext ((merge hb ok code _ _ _ _ _ _).mp eq) (by omega)
  · intro w k t len
    rw [dimensions hb ok s] at len
    have low := (s.2.2.1 (after a t).1).1
    have r : (w,0) ∈ keys u v 1 n := (member s.1 s.2.1).mpr ⟨by decide,by omega⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp r
    change id i = _ at hi
    exact ⟨i,(merge hb ok code _ _ _ _ _ _).mpr (congrArg Prod.fst hi.symm)⟩

#print axioms WordCode.census
#print axioms WordCode.disjoint
end WordCode
