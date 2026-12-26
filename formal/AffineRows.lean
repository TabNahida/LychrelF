import Intersection

/-!
Rows of digits affine in two parameters. In base 16a we can check a whole
range a ≥ st, t ≥ 1, or just its boundary a = st. Verification reduces to
linear inequalities for individual digits and signed integer carries for
each place-value identity. There is no test of a finite list of bases.
-/

namespace AffineRows
open Coded Intersection

/-- Coefficients of u a + v t + w. -/
structure L where
  u : Int
  v : Int
  w : Int
deriving DecidableEq

instance (n : Nat) : OfNat L n := ⟨⟨0,0,n⟩⟩
def base : L := ⟨16,0,0⟩
instance : Add L := ⟨fun x y => ⟨x.u+y.u,x.v+y.v,x.w+y.w⟩⟩
instance : Neg L := ⟨fun x => ⟨-x.u,-x.v,-x.w⟩⟩
instance : Sub L := ⟨fun x y => x + -y⟩
def L.eval (x : L) (a t : Nat) := x.u*a + x.v*t + x.w

structure Range where
  s : Nat
  boundary : Bool := false

structure Inside (d : Range) (a t : Nat) : Prop where
  positive : 1 ≤ t
  lower : d.s * t ≤ a
  exactAt : d.boundary = true → a = d.s * t

variable {a t : Nat} {d : Range}

def nonneg (d : Range) (x : L) : Bool :=
  let slope := x.u*d.s + x.v
  (d.boundary || 0 ≤ x.u) && 0 ≤ slope && 0 ≤ slope + x.w

theorem lower_bound {x : L} (ok : nonneg d x = true) (h : Inside d a t) :
    0 ≤ x.eval a t := by
  simp [nonneg] at ok
  obtain ⟨⟨hu,hv⟩,hw⟩ := ok
  have left : 0 ≤ x.u * ((a:Int) - d.s*t) := by
    rcases hu with e|pos
    · rw [h.exactAt e,Int.natCast_mul,Int.sub_self,Int.mul_zero]
      exact Int.le_refl _
    · have le := h.lower
      apply Int.mul_nonneg pos
      rw [← Int.natCast_mul]
      omega
  have right := Int.mul_nonneg hv (show (0:Int) ≤ t-1 from by have := h.positive; omega)
  unfold L.eval
  grind

@[simp] theorem eval_add (x y : L) : (x+y).eval a t = x.eval a t + y.eval a t := by
  change L.eval ⟨_,_,_⟩ _ _ = _
  simp only [L.eval]
  grind

@[simp] theorem eval_neg (x : L) : (-x).eval a t = -x.eval a t := by
  change L.eval ⟨_,_,_⟩ _ _ = _
  simp only [L.eval]
  grind

@[simp] theorem eval_sub (x y : L) : (x-y).eval a t = x.eval a t - y.eval a t := by
  change (x + -y).eval a t = _
  simp [Int.sub_eq_add_neg]

@[simp] theorem eval_zero : (0:L).eval a t = 0 := by change L.eval ⟨0,0,0⟩ _ _ = _; simp [L.eval]
@[simp] theorem eval_one : (1:L).eval a t = 1 := by change L.eval ⟨0,0,1⟩ _ _ = _; simp [L.eval]
@[simp] theorem eval_base : base.eval a t = ↑(16*a : Nat) := by simp [base,L.eval]

/-- A polynomial listed lowest power of the base first. -/
abbrev Poly := List L
def val (a t : Nat) : Poly → Int
  | [] => 0
  | x :: xs => x.eval a t + ↑(16*a : Nat) * val a t xs

def plus : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y) :: plus xs ys

def shift (n : Nat) (p : Poly) : Poly := List.replicate n 0 ++ p

@[simp] theorem val_plus (p q : Poly) : val a t (plus p q) = val a t p + val a t q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons x xs ih =>
    cases q with
    | nil => simp [plus,val]
    | cons y ys => simp only [plus,val,ih,eval_add]; grind

@[simp] theorem val_shift (n : Nat) (p : Poly) :
    val a t (shift n p) = ↑(16*a : Nat)^n * val a t p := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change val a t (0 :: shift n p) = _
    simp only [val,eval_zero,ih,Int.pow_succ]
    grind

@[simp] theorem val_single (x : L) : val a t [x] = x.eval a t := by simp [val]

@[simp] theorem val_neg (p : Poly) : val a t (p.map Neg.neg) = -val a t p := by
  induction p with
  | nil => simp [val]
  | cons => simp_all only [List.map_cons,val,eval_neg]; grind

def exactZero (d : Range) (x : L) : Bool :=
  x.w == 0 && x.u*d.s + x.v == 0 && (d.boundary || x.u == 0)

theorem zero_sound {x : L} (ok : exactZero d x = true) (h : Inside d a t) :
    x.eval a t = 0 := by
  simp [exactZero] at ok
  obtain ⟨⟨hw,hv⟩,hu⟩ := ok
  unfold L.eval
  rcases hu with e|z
  · rw [h.exactAt e,Int.natCast_mul]
    grind
  · grind

/-- Test the identity by carrying a signed constant to the next column. -/
def balance (d : Range) : Poly → Int → Bool
  | [], c => c == 0
  | x::xs, c =>
    let k := (x.u*d.s + x.v) / (16*d.s)
    exactZero d ⟨x.u-16*k,x.v,x.w+c⟩ && balance d xs k

theorem balance_sound (h : Inside d a t) (p : Poly) (c : Int)
    (ok : balance d p c = true) : val a t p + c = 0 := by
  induction p generalizing c with
  | nil => simpa [val,balance] using ok
  | cons x xs ih =>
    rw [balance,Bool.and_eq_true] at ok
    have eq := zero_sound ok.1 h
    have rest := ih _ ok.2
    rw [val,Int.natCast_mul]
    simp only [L.eval] at eq ⊢
    grind

def same (d : Range) (p q : Poly) := balance d (plus p (q.map Neg.neg)) 0

theorem same_sound {p q : Poly} (ok : same d p q = true) (h : Inside d a t) :
    val a t p = val a t q := by
  have e := balance_sound h _ _ ok
  simp only [val_plus,val_neg] at e
  omega

/-! Conversion to actual base-16a numerals. -/

def legal (d : Range) (x : L) := nonneg d x && nonneg d (base-x-1)
def valid (d : Range) (w : List L) := w.all (legal d)

def dig (ha : 1 < 16*a) (t : Nat) (x : L) : Fin (16*a) :=
  ⟨(x.eval a t).toNat % (16*a), Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one ha)⟩

def read (ha : 1 < 16*a) (t : Nat) (w : List L) := w.map (dig ha t)

variable (ha : 1 < 16*a)
@[simp] theorem read_length (w : List L) : (read ha t w).length = w.length :=
  List.length_map _

theorem digit {x : L} (ok : legal d x = true) (h : Inside d a t) :
    ↑(dig ha t x).val = x.eval a t := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true _ _ |>.mp ok
  have lo' := lower_bound lo h
  have hi' := lower_bound hi h
  simp only [eval_sub,eval_base,eval_one] at hi'
  change Int.ofNat ((x.eval a t).toNat % (16*a)) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Int.toNat_of_nonneg lo'

theorem low_val {w : List L} (ok : valid d w = true) (h : Inside d a t) :
    val a t w = ↑(fromLow (read ha t w)) := by
  induction w with
  | nil => simp [val,read,fromLow]
  | cons x xs ih =>
    rw [valid,List.all_cons,Bool.and_eq_true] at ok
    have he := ih ok.2
    change val _ _ (x::xs) = ↑(fromLow (dig ha t x :: read ha t xs))
    rw [val,fromLow,Int.natCast_add,Int.natCast_mul (16*a),digit ha ok.1 h,he]

theorem word_val {w : List L} (ok : valid d w = true) (h : Inside d a t) :
    val a t w.reverse = ↑(value (read ha t w)) := by
  have rev : valid d w.reverse = true := by simpa [valid] using ok
  simpa [value,read] using low_val ha rev h

theorem reverse_val {w : List L} (ok : valid d w = true) (h : Inside d a t) :
    val a t w = ↑(value (read ha t w).reverse) := by
  simpa [value] using low_val ha ok h

def leading (d : Range) : List L → Bool
  | [] => false
  | x::_ => nonneg d (x-1)

theorem leading_sound {w : List L} (ok : valid d w = true) (yes : leading d w = true)
    (h : Inside d a t) : 0 < lead (read ha t w) := by
  cases w with
  | nil => contradiction
  | cons x xs =>
    rw [valid,List.all_cons,Bool.and_eq_true] at ok
    have e := digit ha ok.1 h
    have l := lower_bound (x:=x-1) yes h
    simp only [eval_sub,eval_one] at l
    change 0 < (dig ha t x).val
    omega

def apart (d : Range) : List L → List L → Bool
  | x::xs,y::ys => nonneg d (x-y-1) || nonneg d (y-x-1) || apart d xs ys
  | _,_ => false

theorem apart_sound {w z : List L} (l : valid d w = true) (r : valid d z = true)
    (ne : apart d w z = true) (h : Inside d a t) : read ha t w ≠ read ha t z := by
  induction w generalizing z with
  | nil => contradiction
  | cons x xs ih =>
    cases z with
    | nil => contradiction
    | cons y ys =>
      rw [valid,List.all_cons,Bool.and_eq_true] at l r
      rw [apart,Bool.or_eq_true,Bool.or_eq_true] at ne
      intro eq
      change dig ha t x :: read ha t xs = dig ha t y :: read ha t ys at eq
      obtain ⟨same,tail⟩ := List.cons.inj eq
      have ex := digit ha l.1 h
      rw [same,digit ha r.1 h] at ex
      rcases ne with (pos|pos)|more
      · have := lower_bound pos h
        simp only [eval_sub,eval_one] at this
        omega
      · have := lower_bound pos h
        simp only [eval_sub,eval_one] at this
        omega
      · exact ih l.2 r.2 more tail

structure Ends where
  l : List L
  r : List L

def Ends.toPair (x : Ends) (ha : 1 < 16*a) (t : Nat) : Pair (16*a) :=
  ⟨read ha t x.l,read ha t x.r⟩

def Ends.ok (x : Ends) (d : Range) :=
  valid d x.l = true ∧ valid d x.r = true ∧ x.l.length = x.r.length

instance (x : Ends) : Decidable (x.ok d) := by unfold Ends.ok; infer_instance

def Ends.mismatch (x : Ends) (d : Range) :=
  x.ok d ∧ apart d x.l x.r.reverse = true

instance (x : Ends) : Decidable (x.mismatch d) := by unfold Ends.mismatch; infer_instance

theorem Ends.different {x : Ends} (ne : x.mismatch d) (h : Inside d a t) :
    (x.toPair ha t).l ≠ (x.toPair ha t).r.reverse := by
  have r : valid d x.r.reverse = true := by simpa [valid] using ne.1.2.1
  simpa [Ends.toPair,read] using apart_sound ha ne.1.1 r ne.2 h

structure Frame where
  ends : Ends
  tile : Bit → Ends
  core : List L

def Frame.row (r : Frame) (ha : 1 < 16*a) (t : Nat) : Row (16*a) :=
  ⟨r.ends.toPair ha t,fun i => (r.tile i).toPair ha t,read ha t r.core⟩

structure Carry where
  grow : Bool
  u : L
  v : L
  f : L

def Carry.scale (m : Carry) := if m.grow then 1 else 0

def Carry.coeff (m : Carry) (a t : Nat) : Coeff :=
  ⟨(16*a)^m.scale,(m.u.eval a t).toNat,(m.v.eval a t).toNat,(m.f.eval a t).toNat⟩

def Carry.ok (m : Carry) (d : Range) :=
  nonneg d m.u = true ∧ nonneg d m.v = true ∧ nonneg d m.f = true

instance (m : Carry) : Decidable (m.ok d) := by unfold Carry.ok; infer_instance

variable {m : Carry}

theorem Carry.eqns (pos : m.ok d) (h : Inside d a t) :
    m.u.eval a t = ↑(m.coeff a t).u ∧ m.v.eval a t = ↑(m.coeff a t).v ∧
    m.f.eval a t = ↑(m.coeff a t).f ∧ (↑(16*a : Nat):Int)^m.scale = ↑(m.coeff a t).a := by
  simp [Carry.coeff,Int.toNat_of_nonneg (lower_bound pos.1 h),
      Int.toNat_of_nonneg (lower_bound pos.2.1 h),Int.toNat_of_nonneg (lower_bound pos.2.2 h)]

/-! Local identities for a core, a tile, and an outer pair. -/

local infixl:65 " ⊞ᵖ " => plus

def core (d : Range) (m : Carry) (x y : List L) : Prop :=
  valid d x = true ∧ valid d y = true ∧ x.length + m.scale = y.length ∧
    same d (x.reverse ⊞ᵖ x ⊞ᵖ shift x.length [m.u] ⊞ᵖ [m.v])
      (y.reverse ⊞ᵖ shift x.length [m.f]) = true

def block (d : Range) (m : Carry) (x y : Ends) : Prop :=
  x.ok d ∧ y.ok d ∧ x.l.length = y.l.length ∧
    same d (x.l.reverse ⊞ᵖ x.r ⊞ᵖ [m.f] ⊞ᵖ shift x.l.length [m.u])
      (shift x.l.length [m.f] ⊞ᵖ shift m.scale y.l.reverse ⊞ᵖ [m.u]) = true ∧
    same d (x.r.reverse ⊞ᵖ x.l ⊞ᵖ [m.v])
      (y.r.reverse ⊞ᵖ shift x.l.length [m.v]) = true

def outer (d : Range) (m : Carry) (x y : Ends) : Prop :=
  x.ok d ∧ y.ok d ∧ x.l.length = y.l.length ∧ leading d x.l = true ∧
    same d (x.l.reverse ⊞ᵖ x.r ⊞ᵖ [m.f]) (shift m.scale y.l.reverse ⊞ᵖ [m.u]) = true ∧
    same d (x.r.reverse ⊞ᵖ x.l) (y.r.reverse ⊞ᵖ shift x.l.length [m.v]) = true

def transition (d : Range) (m : Carry) (r s : Frame) : Prop :=
  m.ok d ∧ core d m r.core s.core ∧ (∀ i, block d m (r.tile i) (s.tile i)) ∧
    outer d m r.ends s.ends

local instance (J : Bit → Prop) [DecidablePred J] : Decidable (∀ i, J i) :=
  decidable_of_iff (∀ x y, J (x,y)) ⟨fun h i => h i.1 i.2, fun h x y => h (x,y)⟩

instance {r s : Frame} : Decidable (transition d m r s) := by
  unfold transition core block outer
  infer_instance

theorem core_sound {x y : List L} (h : Inside d a t) (pos : m.ok d)
    (ok : core d m x y) : Intersection.Fits (m.coeff a t) (read ha t x) (read ha t y) := by
  obtain ⟨hu,hv,hf,_⟩ := Carry.eqns pos h
  obtain ⟨hx,hy,len,e⟩ := ok
  have eq := same_sound e h
  simp only [Intersection.Fits,read_length,mirrorSum]
  constructor
  · rw [← len,Nat.pow_add]; rfl
  · simp only [val_plus,val_shift,val_single,word_val ha hx h,word_val ha hy h,
      reverse_val ha hx h,hu,hv,hf] at eq
    rw [Nat.mul_comm (m.coeff a t).u,Nat.mul_comm (m.coeff a t).f]
    exact_mod_cast eq

theorem block_sound {x y : Ends} (h : Inside d a t) (pos : m.ok d)
    (ok : block d m x y) : Tile (m.coeff a t) (x.toPair ha t) (y.toPair ha t) := by
  obtain ⟨hu,hv,hf,hg⟩ := Carry.eqns pos h
  obtain ⟨⟨xl,xr,lx⟩,⟨yl,yr,ly⟩,len,e,f⟩ := ok
  have hi := same_sound e h
  have lo := same_sound f h
  simp only [Tile,Ends.toPair,read_length]
  refine ⟨lx,ly,len,?_,?_⟩
  · simp only [val_plus,val_shift,val_single,word_val ha xl h,word_val ha yl h,
      reverse_val ha xr h,hu,hf,hg] at hi
    rw [Nat.mul_comm (m.coeff a t).u,Nat.mul_comm (m.coeff a t).f]
    exact_mod_cast hi
  · simp only [val_plus,val_shift,val_single,word_val ha xr h,word_val ha yr h,
      reverse_val ha xl h,hv] at lo
    exact_mod_cast lo

theorem edge {r s : Frame} (h : Inside d a t) (ok : transition d m r s) :
    Edge (m.coeff a t) (r.row ha t) (s.row ha t) := by
  obtain ⟨pos,coreOK,blocks,⟨xl,xr,lx⟩,⟨yl,yr,ly⟩,len,head,e,f⟩ := ok
  obtain ⟨hu,hv,hf,hg⟩ := Carry.eqns pos h
  have hi := same_sound e h
  have lo := same_sound f h
  refine ⟨core_sound ha h pos coreOK,fun i => block_sound ha h pos (blocks i),?_⟩
  simp only [Frame.row,Ends.toPair,read_length]
  refine ⟨lx,ly,len,leading_sound ha xl head h,?_,?_⟩
  · simp only [val_plus,val_shift,val_single,word_val ha xl h,word_val ha yl h,
      reverse_val ha xr h,hu,hf,hg] at hi
    exact_mod_cast hi
  · simp only [val_plus,val_shift,val_single,word_val ha xr h,word_val ha yr h,
      reverse_val ha xl h,hv] at lo
    exact_mod_cast lo

/-- Substitute k t + l for the time parameter. -/
def substT (k l : Nat) (x : L) : L := ⟨x.u,k*x.v,l*x.v+x.w⟩
def Ends.sub (x : Ends) (k l : Nat) : Ends :=
  ⟨x.l.map (substT k l),x.r.map (substT k l)⟩
def Frame.sub (x : Frame) (k l : Nat) : Frame :=
  ⟨x.ends.sub k l,fun i => (x.tile i).sub k l,x.core.map (substT k l)⟩

theorem sub_read (w : List L) (k l : Nat) :
    read ha t (w.map (substT k l)) = read ha (k*t+l) w := by
  have eq : dig ha t ∘ substT k l = dig ha (k*t+l) := by
    funext x
    have same : (substT k l x).eval a t = x.eval a (k*t+l) := by
      simp only [substT,L.eval,Int.natCast_mul,Int.natCast_add]
      grind
    simp only [Function.comp_apply,dig,same]
  simp only [read,List.map_map,eq]

theorem Frame.sub_row (r : Frame) (k l : Nat) :
    (r.sub k l).row ha t = r.row ha (k*t+l) := by
  simp only [Frame.sub,Frame.row,Ends.sub,Ends.toPair,sub_read]

end AffineRows
