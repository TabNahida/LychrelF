import PositiveSteps

/-!
A restriction of ordinary Lychrel membership to set intersection.
The two bits in one column come from opposite halves of the input.
First prove digit identities for arbitrary lists of columns. The
certificate permits one exceptional palindrome test, at time one.
-/

namespace Intersection
open Coded
variable {b : Nat}

abbrev Bit := Bool × Bool
abbrev Bits := List Bit

local instance (J : Bit → Prop) [DecidablePred J] : Decidable (∀ i, J i) :=
  decidable_of_iff (∀ x y, J (x,y)) ⟨fun h i => h i.1 i.2, fun h x y => h (x,y)⟩

structure Row (b : Nat) where
  ends : Pair b
  tile : Bit → Pair b
  core : Word b

def Row.inside (r : Row b) : Bits → Word b
  | [] => r.core
  | i :: w => (r.tile i).wrap (r.inside w)

def Row.word (r : Row b) (w : Bits) := r.ends.wrap (r.inside w)
def Row.num (r : Row b) (w : Bits) := value (r.word w)

/-- Four small coefficients shared by all tiles of an addition. -/
structure Coeff where
  a : Nat
  u : Nat
  v : Nat
  f : Nat

def Fits (m : Coeff) (x y : Word b) : Prop :=
  b ^ x.length * m.a = b ^ y.length ∧
  mirrorSum x + m.u * b ^ x.length + m.v = value y + m.f * b ^ x.length

def Tile (m : Coeff) (x y : Pair b) : Prop :=
  x.l.length = x.r.length ∧ y.l.length = y.r.length ∧ x.l.length = y.l.length ∧
  value x.l + value x.r.reverse + m.f + m.u * b ^ x.l.length =
    m.f * b ^ x.l.length + m.a * value y.l + m.u ∧
  value x.r + value x.l.reverse + m.v = value y.r + b ^ x.l.length * m.v

def Edge (m : Coeff) (r s : Row b) : Prop :=
  let x := r.ends
  let y := s.ends
  Fits m r.core s.core ∧ (∀ i, Tile m (r.tile i) (s.tile i)) ∧
  x.l.length = x.r.length ∧ y.l.length = y.r.length ∧ x.l.length = y.l.length ∧
  0 < lead x.l ∧
  value x.l + value x.r.reverse + m.f = m.a * value y.l + m.u ∧
  value x.r + value x.l.reverse = value y.r + b ^ x.l.length * m.v

instance (m : Coeff) (r s : Row b) : Decidable (Edge m r s) := by
  unfold Edge Fits Tile
  dsimp only
  infer_instance

private theorem wrapLength (x : Pair b) (y : Word b) (h : x.l.length = x.r.length) :
    b ^ (x.wrap y).length = b ^ x.l.length * (b ^ y.length * b ^ x.l.length) := by
  simp only [Pair.wrap,List.length_append,Nat.pow_add,h]

variable {r s : Row b} {m : Coeff}

private theorem fit (e : Edge m r s) (w : Bits) : Fits m (r.inside w) (s.inside w) := by
  induction w with
  | nil => exact e.1
  | cons i w ih =>
    obtain ⟨hl,hs⟩ := ih
    obtain ⟨h1,h2,h3,ht,hd⟩ := e.2.1 i
    rw [Row.inside, Row.inside]
    unfold Fits
    rw [sum_wrap _ _ h1, val_wrap _ _ h2, wrapLength _ _ h1, wrapLength _ _ h2, ← h3]
    constructor <;> grind

theorem step (hb : 1 < b) (e : Edge m r s) (w : Bits) :
    add hb (r.num w) = s.num w := by
  obtain ⟨hl,hs⟩ := fit e w
  obtain ⟨_,_,h1,h2,h3,h4,ht,hd⟩ := e
  have pos : 0 < lead (r.word w) := lead_append _ _ h4
  rw [Row.num,add,(correct hb _ pos).2]
  change mirrorSum (r.ends.wrap (r.inside w)) = value (s.ends.wrap (s.inside w))
  rw [sum_wrap _ _ h1,val_wrap _ _ h2,← h3]
  grind

def Asym (r : Row b) := r.ends.l ≠ r.ends.r.reverse
instance (r : Row b) : Decidable (Asym r) := by unfold Asym; infer_instance

private theorem sym {x : Pair b} {y : Word b} (h : x.l.length = x.r.length) :
    x.wrap y = (x.wrap y).reverse ↔ x.l = x.r.reverse ∧ y = y.reverse := by
  simp only [Pair.wrap, List.reverse_append, List.append_assoc]
  constructor
  · intro e
    have first : x.l = x.r.reverse := List.append_inj_left e (by simp [h])
    rw [first,List.reverse_reverse] at e
    exact ⟨first,List.append_cancel_right (List.append_cancel_left e)⟩
  · rintro ⟨first,eq⟩
    rw [first,← eq,List.reverse_reverse]

theorem both (hb : 1 < b) (e : Edge m r s) (w : Bits) :
    (VanLandingham.Lychrel b (r.num w) ↔ Lychrel hb (s.num w)) ∧
    (Lychrel hb (r.num w) ↔ Lychrel hb (s.num w) ∧ r.word w ≠ (r.word w).reverse) := by
  have leadW : 0 < lead (r.word w) := lead_append _ _ e.2.2.2.2.2.1
  obtain ⟨le,actual⟩ := correct hb _ leadW
  have nonzero : 0 < (r.word w).length := by
    cases h : r.word w with
    | nil => simp [h,lead] at leadW
    | cons => simp
  have pos : 0 < r.num w := Nat.lt_of_lt_of_le nonzero le
  have shift := VanLandingham.next_iff hb pos
  rw [Ordinary.reversal hb] at shift
  change VanLandingham.Lychrel b (r.num w) ↔ Lychrel hb (add hb (r.num w)) at shift
  rw [step hb e] at shift
  refine ⟨shift,?_⟩
  rw [VanLandingham.strict_iff hb,shift,ne_eq,Ordinary.palindrome hb]
  change _ ∧ ¬(digits hb (value (r.word w)) = (digits hb (value (r.word w))).reverse) ↔ _
  rw [actual,List.reverse_reverse,eq_comm (a := (r.word w).reverse)]

theorem mismatch (e : Edge m r s) (ne : Asym r) (w : Bits) :
    r.word w ≠ (r.word w).reverse :=
  fun eq => ne (((sym e.2.2.1).mp eq).1)

def Detector (s : Row b) : Prop :=
  s.ends.l = s.ends.r.reverse ∧ s.core = s.core.reverse ∧
    ∀ i, (s.tile i).l = (s.tile i).r.reverse ↔ i ≠ (true,true)

instance (s : Row b) : Decidable (Detector s) := by unfold Detector; infer_instance

theorem detects (e : Edge m r s) (ok : Detector r) (w : Bits) :
    r.word w = (r.word w).reverse ↔ (true,true) ∉ w := by
  rw [Row.word,sym e.2.2.1,and_iff_right ok.1]
  induction w with
  | nil => exact iff_of_true ok.2.1 (by simp)
  | cons i w ih =>
    rw [Row.inside,sym (e.2.1 i).1, ok.2.2,ih]
    simp [ne_comm]

-- A chain starts with the detector. Every later row has a fixed
-- mismatch until the construction reaches an independently certified family.
abbrev Links (b : Nat) := List (Coeff × Row b)

def Chain (last : Row b) : Row b → Links b → Coeff → Prop
  | r, [], a => Edge a r last
  | r, (m,s) :: tail, a => Edge m r s ∧ Asym s ∧ Chain last s tail a

@[instance_reducible] def chainDec (last r : Row b) (path : Links b) (a : Coeff) :
    Decidable (Chain last r path a) :=
  match path with
  | [] => inferInstanceAs (Decidable (Edge a r last))
  | (m,s) :: t =>
    letI : Decidable (Chain last s t a) := chainDec last s t a
    inferInstanceAs (Decidable (Edge m r s ∧ Asym s ∧ Chain last s t a))

attribute [instance] chainDec

private theorem chain_iff (hb : 1 < b) {last : Row b} {path : Links b}
    (h : Chain last r path m) (w : Bits) (safe : Lychrel hb (last.num w)) :
    Lychrel hb (r.num w) ↔ r.word w ≠ (r.word w).reverse := by
  induction path generalizing r with
  | nil =>
    rw [(both hb (m:=m) (s:=last) h w).2, and_iff_right safe]
  | cons x t ih =>
    obtain ⟨e,ne,tail⟩ := h
    have good : Lychrel hb (x.2.num w) := by
      rw [ih tail]
      cases t with
      | nil => exact mismatch (m:=m) (s:=last) tail ne w
      | cons y ys => exact mismatch (m:=y.1) (s:=y.2) tail.1 ne w
    rw [(both hb e w).2, and_iff_right good]

def band (hb : 1 < b) (n : Nat) : Pair b :=
  ⟨List.replicate n (PowerBases.digit hb true),List.replicate n (PowerBases.digit hb false)⟩

def target (hb : 1 < b) (u v h : Nat) : Row b :=
  let t := PowerBases.a b
  let l := PowerBases.asWord hb t.x ++ (band hb u).l
  let z := (band hb v).wrap (PowerBases.asWord hb t.z)
  let r := (band hb u).r ++ PowerBases.asWord hb t.y
  ⟨⟨l,r⟩,fun _ => band hb h,z⟩

private theorem tile_sum (hb : 1 < b) (u v : Nat) (x : Word b) :
    (band hb u).wrap ((band hb v).wrap x) = (band hb (u+v)).wrap x := by
  simp only [band,Pair.wrap,List.append_assoc,List.replicate_append_replicate,Nat.add_comm v u]
  rw [← List.append_assoc,List.replicate_append_replicate]

private theorem middle_target (hb : 1 < b) (u v h : Nat) (w : Bits) :
    (target hb u v h).inside w =
    (band hb (h*w.length+v)).wrap (PowerBases.asWord hb (PowerBases.a b).z) := by
  induction w with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add]; rfl
  | cons i w ih =>
    rw [Row.inside,ih,List.length_cons,Nat.mul_succ]
    change (band hb h).wrap _ = _
    rw [tile_sum,show h+(h*w.length+v) = h*w.length+h+v by omega]

theorem at_target (hb : 1 < b) (u v h : Nat) (w : Bits) :
    (target hb u v h).num w = (PowerBases.a b).num b (u+(h*w.length+v)) := by
  obtain ⟨goodX,goodZ,goodY,_⟩ := PowerBases.a_ok hb
  rw [← PowerBases.evaluate hb goodX goodZ goodY, Row.num, Row.word, middle_target]
  congr 1
  have eq := tile_sum hb u (h*w.length+v) (PowerBases.asWord hb (PowerBases.a b).z)
  let x := PowerBases.asWord hb (PowerBases.a b).x
  let y := PowerBases.asWord hb (PowerBases.a b).y
  have same := congrArg (fun z => x ++ z ++ y) eq
  simpa only [x,y,target,Pair.wrap,PowerBases.Frame.word,RunCertificate.word,
      band,PowerBases.a,Bool.not_true,List.append_assoc] using same

structure Plan (b : Nat) where
  input : Row b
  first : Row b
  step0 : Coeff
  tail : Links b
  finish : Coeff
  u : Nat
  v : Nat
  h : Nat

def Leads (p : Plan b) (last : Row b) : Prop :=
  Edge p.step0 p.input p.first ∧ Asym p.input ∧ Detector p.first ∧
    Chain last p.first p.tail p.finish

def Sound (hb : 1 < b) (p : Plan b) := Leads p (target hb p.u p.v p.h)

variable {p : Plan b}

private theorem route (hb : 1 < b) {last : Row b} {path : Links b}
    (h : Chain last r path m) (w : Bits) :
    iterate hb (r.num w) (path.length + 1) = last.num w := by
  induction path generalizing r with
  | nil =>
    change Edge m r last at h
    exact step hb h w
  | cons x xs ih =>
    obtain ⟨e,_,tail⟩ := h
    rw [List.length_cons,iterate,step hb e]
    exact ih tail

theorem Leads.arrival (hb : 1 < b) {last : Row b} (ok : Leads p last) (w : Bits) :
    iterate hb (p.input.num w) (p.tail.length + 2) = last.num w := by
  rw [iterate,step hb ok.1,route hb ok.2.2.2]

theorem arrival (hb : 1 < b) (ok : Sound hb p) (w : Bits) :
    iterate hb (p.input.num w) (p.tail.length + 2) =
    (PowerBases.a b).num b (p.u + (p.h*w.length+p.v)) := by
  rw [iterate,step hb ok.1,route hb ok.2.2.2,at_target]

theorem Leads.after_two (hb : 1 < b) {last : Row b} (ok : Leads p last)
    (w : Bits) (safe : Lychrel hb (last.num w)) : Lychrel hb (iterate hb (p.input.num w) 2) := by
  rw [iterate,step hb ok.1,iterate,iterate]
  have path := ok.2.2.2
  cases ht : p.tail with
  | nil =>
    rw [ht] at path
    rwa [step hb (m:=p.finish) (s:=last) path]
  | cons z t =>
    rw [ht] at path
    obtain ⟨e,ne,tail⟩ := path
    rw [step hb e,chain_iff hb tail w safe]
    cases t with
    | nil => exact mismatch (m:=p.finish) (s:=last) tail ne w
    | cons y ys => exact mismatch (m:=y.1) (s:=y.2) tail.1 ne w

theorem Leads.reduction (hb : 1 < b) {last : Row b} (ok : Leads p last) (w : Bits) (safe : Lychrel hb (last.num w)) :
    (Lychrel hb (p.input.num w) ↔ (true,true) ∈ w) ∧
    (VanLandingham.Lychrel b (p.input.num w) ↔ (true,true) ∈ w) := by
  obtain ⟨e,ne,test,path⟩ := ok
  have det : p.first.word w = (p.first.word w).reverse ↔ (true,true) ∉ w := by
    cases h : p.tail with
    | nil =>
      rw [h] at path
      exact detects (m:=p.finish) (s:=last) path test w
    | cons y t =>
      rw [h] at path
      exact detects (m:=y.1) (s:=y.2) path.1 test w
  rw [(both hb e w).1,(both hb e w).2,and_iff_left (mismatch e ne w),chain_iff hb path w safe]
  simp [ne_eq,det]

theorem after_two (hb : 1 < b) {j : Nat} (pow : b = 2^(j+1)) (ok : Sound hb p)
    (w : Bits) : Lychrel hb (iterate hb (p.input.num w) 2) := by
  apply Leads.after_two hb ok
  rw [at_target]
  exact PowerBases.family pow _

theorem reduction (hb : 1 < b) {j : Nat} (pow : b = 2^(j+1)) (ok : Sound hb p) (w : Bits) :
    (Lychrel hb (p.input.num w) ↔ (true,true) ∈ w) ∧
    (VanLandingham.Lychrel b (p.input.num w) ↔ (true,true) ∈ w) := by
  apply Leads.reduction hb ok
  rw [at_target]
  exact PowerBases.family pow _

def Independent (r : Row b) (left right h : Nat) : Prop :=
  r.ends.l.length = left ∧ r.ends.r.length + r.core.length = right ∧
    ∀ i, (r.tile i).l = (r.tile (i.1,false)).l ∧ (r.tile i).r = (r.tile (false,i.2)).r ∧
        (r.tile i).l.length = h ∧ (r.tile i).r.length = h

instance (p : Plan b) (last : Row b) : Decidable (Leads p last) := by unfold Leads; infer_instance
instance (hb : 1 < b) (p : Plan b) : Decidable (Sound hb p) := by unfold Sound; infer_instance
instance (r : Row b) (left right h : Nat) : Decidable (Independent r left right h) := by
  unfold Independent
  infer_instance

def Row.high (r : Row b) : List Bool → Word b
  | [] => []
  | x :: xs => (r.tile (x,false)).l ++ r.high xs

def Row.low (r : Row b) : List Bool → Word b
  | [] => []
  | y :: ys => r.low ys ++ (r.tile (false,y)).r

variable {left right h : Nat}

private theorem decompose (data : Independent r left right h) (w : Bits) :
    r.inside w = r.high (w.map Prod.fst) ++ r.core ++ r.low (w.map Prod.snd) := by
  induction w with
  | nil => simp [Row.inside,Row.high,Row.low]
  | cons i w ih =>
    obtain ⟨l,r',_⟩ := data.2.2 i
    simp only [Row.inside,ih,List.map_cons,Row.high,Row.low,Pair.wrap,l,r',List.append_assoc]

private theorem sizes (data : Independent r left right h) (w : List Bool) :
    (r.high w).length = h*w.length ∧ (r.low w).length = h*w.length := by
  induction w with
  | nil => simp [Row.high,Row.low]
  | cons t w ih =>
    have hi := (data.2.2 (t,false)).2.2.1
    have lo := (data.2.2 (false,t)).2.2.2
    simp only [Row.high,Row.low,List.length_append,List.length_cons,hi,lo,ih.1,ih.2,Nat.mul_succ]
    constructor <;> first | trivial | omega

def Common {m : Nat} (x y : Fin m → Bool) := ∃ i, x i = true ∧ y i = true

/-- The cut can run anywhere through the fixed centre. The start of
every row is nonzero, so all concatenations are canonical digit strings. -/
def Restriction (hb : 1 < b) (left right h : Nat) : Prop :=
  ∀ m : Nat, ∃ hi lo : (Fin m → Bool) → Word b,
    (∀ x, 0 < lead (hi x) ∧ (hi x).length = left+h*m ∧ (lo x).length = right+h*m) ∧
    (∀ x y, (Lychrel hb (value (hi x ++ lo y)) ↔ Common x y) ∧
            (VanLandingham.Lychrel b (value (hi x ++ lo y)) ↔ Common x y))

theorem Leads.restrict (hb : 1 < b) {last : Row b} (ok : Leads p last)
    (safe : ∀ w, Lychrel hb (last.num w))
    (data : Independent p.input left right h) (k : Nat) (le : k ≤ p.input.core.length) :
    Restriction hb (left+k) (right-k) h := by
  intro m
  let hi := fun x : Fin m → Bool =>
    p.input.ends.l ++ (p.input.high (List.ofFn x) ++ p.input.core.take k)
  let lo := fun y : Fin m → Bool =>
    p.input.core.drop k ++ p.input.low (List.ofFn y) ++ p.input.ends.r
  refine ⟨hi,lo,?_,?_⟩
  · intro x
    have hs := sizes data (List.ofFn x)
    have endLen := data.2.1
    refine ⟨lead_append _ _ ok.1.2.2.2.2.2.1,?_⟩
    simp only [hi,lo,List.length_append,hs.1,hs.2,data.1,List.length_ofFn,
               List.length_take,List.length_drop]
    constructor <;> first | trivial | omega
  · intro x y
    let w := List.ofFn (fun i => (x i,y i))
    have decom : p.input.num w = value (hi x ++ lo y) := by
      unfold Row.num Row.word
      rw [decompose data]
      simp only [hi,lo,w,List.map_ofFn,Function.comp_def,Pair.wrap,List.append_assoc]
      rw [← List.append_assoc (p.input.core.take k),List.take_append_drop]
    have hit : (true,true) ∈ w ↔ Common x y := by
      simp [w,List.mem_ofFn,Common]
    simpa only [decom,hit] using Leads.reduction hb ok w (safe w)

theorem restrict (hb : 1 < b) {j : Nat} (pow : b = 2^(j+1)) (ok : Sound hb p)
    (data : Independent p.input left right h) (k : Nat) (le : k ≤ p.input.core.length) :
    Restriction hb (left+k) (right-k) h := by
  apply Leads.restrict hb ok _ data k le
  intro w
  rw [at_target]
  exact PowerBases.family pow _

-- A machine with n states that scans the ordinary digits, most
-- significant first. It may disregard strings with leading zeros.
structure Machine (b n : Nat) where
  start : Fin n
  update : Fin n → Fin b → Fin n
  accept : Fin n → Prop

def Machine.correctAt {n : Nat} (a : Machine b n) (P : Nat → Prop) (d : Nat) : Prop :=
  ∀ w : Word b, 0 < lead w → w.length = d →
    (a.accept (w.foldl a.update a.start) ↔ P (value w))

def Regular (b : Nat) (P : Nat → Prop) : Prop :=
  ∃ (n : Nat) (a : Machine b n), ∀ d, a.correctAt P d

private def push {m : Nat} (t : Bool) (x : Fin m → Bool) : Fin (m+1) → Bool :=
  Fin.cases (motive := fun _ => Bool) t x

theorem many (m : Nat) :
    ∃ xs : List (Fin m → Bool), xs.Nodup ∧ xs.length = 2^m := by
  induction m with
  | zero => exact ⟨[fun _ => false],by simp,rfl⟩
  | succ m ih =>
    obtain ⟨xs,nd,len⟩ := ih
    have good (t : Bool) : (xs.map (push t)).Nodup := by
      refine List.Pairwise.map _ (fun a b ne he => ne ?_) nd
      funext i
      exact congrFun he i.succ
    refine ⟨xs.map (push false) ++ xs.map (push true), List.nodup_append.mpr
      ⟨good _,good _,?_⟩, by simp [len,Nat.pow_succ,Nat.mul_two]⟩
    intro x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    have absurd : false = true := congrFun eq 0
    contradiction

private theorem distinguish {m : Nat} {x z : Fin m → Bool}
    (same : ∀ y, Common x y ↔ Common z y) : x = z := by
  funext i
  let y : Fin m → Bool := fun j => decide (j = i)
  have eq := same y
  have h (v : Fin m → Bool) : Common v y ↔ v i = true := by simp [Common,y]
  rw [h,h] at eq
  exact Bool.eq_iff_iff.mpr eq

/-- Even when a new machine can be chosen for each length. -/
theorem states {hb : 1 < b} (cut : Restriction hb left right h)
    {P : Nat → Prop} (which : P = Lychrel hb ∨ P = VanLandingham.Lychrel b)
    {n m : Nat} (a : Machine b n)
    (ok : a.correctAt P (left+right+2*h*m)) : 2^m ≤ n := by
  obtain ⟨hi,lo,sz,law⟩ := cut m
  let f := fun x => (hi x).foldl a.update a.start
  have reads (x y) : a.accept ((lo y).foldl a.update (f x)) ↔ Common x y := by
    have pos := lead_append _ (lo y) (sz x).1
    have len : (hi x ++ lo y).length = left+right+2*h*m := by
      rw [List.length_append,(sz x).2.1,(sz y).2.2,Nat.mul_assoc]
      omega
    have eq := ok _ pos len
    rw [List.foldl_append] at eq
    apply eq.trans
    rcases which with rfl | rfl
    · exact (law x y).1
    · exact (law x y).2
  have inj : Function.Injective f := by
    intro x z e
    apply distinguish
    intro y
    rw [← reads x y,← reads z y,e]
  obtain ⟨xs,nd,len⟩ := many m
  have bound : (xs.map f).Nodup := List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) nd
  have le := bound.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map,List.length_finRange,len] using le

theorem nonregular {hb : 1 < b} (cut : Restriction hb left right h) :
    ¬Regular b (Lychrel hb) ∧ ¬Regular b (VanLandingham.Lychrel b) := by
  constructor
  · rintro ⟨n,a,ok⟩
    exact Nat.not_le.mpr Nat.lt_two_pow_self (states cut (.inl rfl) (m:=n) a (ok _))
  · rintro ⟨n,a,ok⟩
    exact Nat.not_le.mpr Nat.lt_two_pow_self (states cut (.inr rfl) (m:=n) a (ok _))

#print axioms Intersection.arrival
#print axioms Intersection.after_two
#print axioms Intersection.reduction
#print axioms Intersection.restrict
#print axioms Intersection.states
#print axioms Intersection.nonregular
end Intersection
