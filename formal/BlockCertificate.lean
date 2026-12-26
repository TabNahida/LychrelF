import RunCertificate

/-!
One arbitrary nonempty word grows between two fixed flanks. Each row
stores the three words by value and width, including any leading zeros.
The first difference of a row is geometric, with ratio b^r. Checking a
step at zero and on first differences therefore suffices for all k.
-/
namespace BlockCertificate
open Coded Ordinary
open RunCertificate (fixedReverse fixed_correct leading)

variable {b r : Nat}

def copies (u : Word b) : Nat → Word b
  | 0 => []
  | k+1 => u ++ copies u k

@[simp] theorem copies_length (u : Word b) (k : Nat) :
    (copies u k).length = u.length * k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem copies_rev (u : Word b) (k : Nat) :
    (copies u k).reverse = copies u.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have move (v : Word b) (a : Nat) : copies v a ++ v = v ++ copies v a := by
      induction a with
      | zero => simp [copies]
      | succ a i => rw [copies, List.append_assoc, i]
    rw [copies, List.reverse_append, ih, move, copies]

def word (x u y : Word b) (k : Nat) : Word b := (x ++ copies u k) ++ y

theorem turn_word (x u y : Word b) (k : Nat) :
    (word x u y k).reverse = word y.reverse u.reverse x.reverse k := by
  simp only [word, List.reverse_append, copies_rev, List.append_assoc]

structure Row where
  w : Nat
  v : Nat
  d : Nat
  x : Nat
  u : Nat
  y : Nat

def Row.turn (p : Row) (b r : Nat) : Row :=
  ⟨p.v, p.w, p.d, fixedReverse b p.d p.v p.y, fixedReverse b p.d r p.u,
    fixedReverse b p.d p.w p.x⟩

def Row.legal (p : Row) (b r : Nat) : Prop :=
  0 < p.w ∧ 0 < p.v ∧ 0 < r ∧ p.w ≤ 2^p.d ∧ p.v ≤ 2^p.d ∧ r ≤ 2^p.d ∧
  b^(p.w-1) ≤ p.x ∧ p.x < b^p.w ∧ p.u < b^r ∧ p.y < b^p.v ∧
  p.x / b^(p.w-min p.w p.v) ≠ (p.turn b r).x / b^(p.v-min p.w p.v)

instance (p : Row) (b r : Nat) : Decidable (p.legal b r) := by
  unfold Row.legal
  infer_instance

def Row.delta (p : Row) (b r : Nat) := (p.x * (b^r-1) + p.u) * b^p.v

def Row.num (p : Row) (b r : Nat) : Nat → Nat
  | 0 => p.x * b^p.v + p.y
  | k+1 => p.num b r k + b^(r*k) * p.delta b r

theorem evaluate (hb : 1 < b) (p : Row) (x u y : Word b)
    (vx : value x = p.x) (vu : value u = p.u) (vy : value y = p.y)
    (lu : u.length = r) (ly : y.length = p.v) (k : Nat) :
    p.num b r k = value (word x u y k) := by
  induction k with
  | zero => simp [Row.num, word, copies, value_append, vx, vy, ly]
  | succ k ih =>
    have hp : b^r-1+1 = b^r := Nat.sub_add_cancel (Nat.pow_pos (by omega))
    rw [Row.num, ih]
    simp only [word, copies, value_append, List.length_append, copies_length, lu, ly, vx, vu, vy,
               Row.delta, Nat.pow_add]
    grind

theorem take_value (hb : 1 < b) (x : Word b) (m : Nat) :
    value (x.take m) = value x / b^(x.length-m) := by
  have eq : value x = value (x.take m) * b^(x.length-m) + value (x.drop m) := by
    simpa only [List.length_drop,List.take_append_drop] using
      (value_append (x.take m) (x.drop m))
  have bound := EndpointGrowth.word_bound hb (x.drop m)
  rw [List.length_drop] at bound
  rw [eq, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
      Nat.div_eq_of_lt bound, Nat.zero_add]

theorem meaning (hb : 1 < b) {p : Row} (ok : p.legal b r) (k : Nat) :
    0 < p.num b r k ∧ p.num b r k ≠ rev b (p.num b r k) ∧
    (p.turn b r).num b r k = rev b (p.num b r k) ∧
    (digits hb (p.num b r k)).length = p.w + r*k + p.v := by
  obtain ⟨pw,pv,_,wx,wy,wu,big,hx,hu,hy,diff⟩ := ok
  obtain ⟨x,lx,vx⟩ := EndpointGrowth.fixed_width hb p.w p.x hx
  obtain ⟨u,lu,vu⟩ := EndpointGrowth.fixed_width hb r p.u hu
  obtain ⟨y,ly,vy⟩ := EndpointGrowth.fixed_width hb p.v p.y hy
  have eq := evaluate hb p x u y vx vu vy lu ly k
  have front : 0 < lead (word x u y k) :=
    lead_append _ _ (lead_append _ _ (leading hb _ (by omega) (by rwa [lx,vx])))
  have fx := fixed_correct hb wx x lx
  have fy := fixed_correct hb wy y ly
  have fu := fixed_correct hb wu u lu
  rw [vx] at fx
  rw [vy] at fy
  rw [vu] at fu
  obtain ⟨lower,digs⟩ := correct hb _ front
  have len : (word x u y k).length = p.w + r*k + p.v := by
    rw [word, List.length_append, List.length_append, lx, ly, copies_length, lu]
  rw [eq, reversal hb, digs, List.length_reverse]
  refine ⟨by omega, ?_, ?_, len⟩
  · intro he
    have pal := (palindrome hb (value (word x u y k))).mp (by
      rw [reversal hb,digs]; exact he)
    rw [digs,List.reverse_reverse,turn_word] at pal
    let w := min p.w p.v
    have same := congrArg (fun t : Word b => value (t.take w)) pal
    simp only [word, List.append_assoc] at same
    have wx' : w ≤ x.length := by rw [lx]; exact Nat.min_le_left _ _
    have wy' : w ≤ y.reverse.length := by rw [List.length_reverse,ly]; exact Nat.min_le_right _ _
    rw [List.take_append_of_le_length wy', List.take_append_of_le_length wx',
        take_value hb, take_value hb, List.length_reverse, ly, lx, vx, ← fy] at same
    exact diff same.symm
  · rw [turn_word]
    exact evaluate hb (p.turn b r) _ _ _ fy.symm fu.symm fx.symm
      (by simp [lu]) (by simp [Row.turn,lx])
      k

def Follows (b r h : Nat) (p q : Row) : Prop :=
  p.num b r 0 + (p.turn b r).num b r 0 = q.num b r h ∧
  p.delta b r + (p.turn b r).delta b r = b^(r*h) * q.delta b r

instance (b r h : Nat) (p q : Row) : Decidable (Follows b r h p q) := by
  unfold Follows
  infer_instance

theorem follows (hb : 1 < b) {h : Nat} {p q : Row} (hp : p.legal b r)
    (edge : Follows b r h p q) (k : Nat) :
    add hb (p.num b r k) = q.num b r (k+h) := by
  rw [add, ← reversal hb, ← (meaning hb hp k).2.2.1]
  induction k with
  | zero => rw [Nat.zero_add]; exact edge.1
  | succ k ih =>
    rw [Nat.succ_add, Row.num, Row.num, Row.num,
        Nat.add_add_add_comm, ih, ← Nat.mul_add, edge.2, Nat.mul_add r, Nat.pow_add,
        Nat.mul_assoc]

def chain (b r h : Nat) (first : Row) : Row → List Row → Bool
  | x, [] => decide (x.legal b r) && decide (Follows b r h x first)
  | x, y :: rest =>
    decide (x.legal b r) && decide (Follows b r 0 x y) && chain b r h first y rest

variable {first x : Row} {h : Nat} {xs : List Row}

theorem legal (path : chain b r h first x xs = true) : x.legal b r := by
  cases xs <;> simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
  · exact path.1
  · exact path.1.1

theorem traverse (hb : 1 < b)
    (path : chain b r h first x xs = true) (k : Nat) :
    iterate hb (x.num b r k) (xs.length+1) = first.num b r (k+h) ∧
    ∀ t, t ≤ xs.length →
      let u := iterate hb (x.num b r k) t
      u ≠ rev b u := by
  induction xs generalizing x with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    refine ⟨follows hb path.1 path.2 k,?_⟩
    intro t ht
    rw [show t = 0 by simpa using ht]
    exact (meaning hb path.1 k).2.1
  | cons y ys ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    obtain ⟨ret,safe⟩ := ih path.2
    have step := follows hb path.1.1 path.1.2 k
    rw [Nat.add_zero] at step
    constructor
    · rw [iterate,step,List.length_cons]
      exact ret
    · intro t ht
      cases t with
      | zero => exact (meaning hb path.1.1 k).2.1
      | succ t =>
        simp only [iterate,step]
        exact safe t (by simpa using ht)

theorem checked (hb : 1 < b) (path : chain b r h first first xs = true) (k : Nat) :
    Lychrel hb (first.num b r k) := by
  apply (equivalence hb _).mpr
  refine ⟨(meaning hb (legal path) k).1,?_⟩
  intro t
  rw [orbit_eq hb]
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    obtain ⟨ret,safe⟩ := traverse hb path k
    by_cases small : t ≤ xs.length
    · exact safe t small
    have eq : iterate hb (first.num b r k) t =
        iterate hb (first.num b r (k+h)) (t-(xs.length+1)) := by
      rw [← ret, ← iterate_sum,Nat.add_sub_of_le (by omega)]
    rw [eq]
    exact ih _ (by omega) _

#print axioms BlockCertificate.meaning
#print axioms BlockCertificate.follows
#print axioms BlockCertificate.traverse
#print axioms BlockCertificate.checked

end BlockCertificate
