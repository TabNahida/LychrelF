import EndPattern
import MaximumWord

/-!
A strip with complementary outside digits can move inward. The width of the
remaining centre drops by one at each overflow, while both outer runs grow.
This certifies arbitrarily many finite rounds, not infinite avoidance.
-/
namespace SlidingEnds
open Coded EndPattern EndAgreement
variable {b : Nat}

def bar (x : Word b) := x.map Maximum.flip
def inner (p : Row b) : Pair b := ⟨bar p.l, bar p.h⟩
def amount (p : Row b) (k : Nat) (z : Word b) :=
  num p k ((inner p).wrap z)
def extendPair (q : Row b) (l : Nat) : Pair b :=
  if l=0 then inner q else ⟨q.u ++ bar q.l, bar q.h ++ q.v⟩

/-- The equivalent deficit equation is S(complement x) = b^l * complement y. -/
def loss (x y : Word b) (l : Nat) : Prop :=
  x.length = y.length+l ∧ mirrorSum x+1 = b^x.length+(b-1)*l+b^l*value y

def seam (p q : Pair b) (l r d : Nat) : Prop :=
  let B := b^p.l.length
  let C := b^q.l.length
  p.l.length = p.r.length ∧ q.l.length = q.r.length ∧
  q.l.length = p.l.length + l ∧
  ((value p.l+value p.r.reverse)*B+B+r*B*B)*b^l = value q.l*C+B*B*b^l ∧
  (b-1)*l*B+value p.r+value p.l.reverse+d = value q.r+B

theorem matchGap {p q : Pair b} {l r d : Nat} {x y : Word b}
    (h : seam p q l r d) (e : loss x y l) : middle (p.wrap x) (q.wrap y) l r d := by
  obtain ⟨a,b',c,f,g⟩ := h
  constructor
  · simp only [Pair.wrap,List.length_append]; have := e.1; omega
  change mirrorSum (p.wrap x) + _ + _ = _
  rw [sum_wrap p x a,val_wrap q y b']
  have pw : b^(p.wrap x).length = b^p.l.length * b^x.length * b^p.l.length := by
    simp only [Pair.wrap,List.length_append,Nat.pow_add,a,Nat.mul_assoc]
  have pc : b^q.l.length = b^p.l.length * b^l := by rw [c,Nat.pow_add]
  have px : b^x.length = b^y.length * b^l := by rw [e.1,Nat.pow_add]
  have f' := congrArg (· * b^y.length) f
  have e' := congrArg (· * b^p.l.length) e.2
  rw [pw]
  simp only [pc,px,Nat.add_mul,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at f' e' g ⊢
  omega

def slip (p q : Row b) (l r d : Nat) : Prop :=
  link p q l r d ∧ p.h ≠ p.l.reverse ∧ l ≤ 1 ∧ d ≤ 1 ∧ r = b^l*d ∧
  (l = 1 → q.u.length = 1 ∧ value q.u + d = b*d ∧
    value q.v+1+b*d = b+d)

instance (p q : Row b) (l r d : Nat) : Decidable (slip p q l r d) := by
  unfold slip
  infer_instance

theorem complement (x : Word b) : value x + value (bar x) + 1 = b^x.length := by
  simpa only [bar,value,List.map_reverse,List.length_reverse] using Maximum.complement x.reverse

theorem innerRule {p q : Row b} {l r d : Nat} (hb : 1 < b) (h : slip p q l r d) :
    seam (inner p) (extendPair q l) l r d := by
  obtain ⟨⟨hp,hq,w,_,eq,_⟩,_,hl,_,rfl,hh⟩ := h
  have a := hp.2.1
  have c := hq.2.1
  have u := complement p.h
  have v := complement p.l
  have x := complement p.h.reverse
  have y := complement p.l.reverse
  have z := complement q.h
  have t := complement q.l
  rw [List.length_reverse] at x y
  obtain ⟨i,j⟩ := eq
  simp only [high,low] at i j
  simp only [bar,List.map_reverse,← c,← w,← a] at x y u v z t i j
  have bn : b-1+1=b := by omega
  rcases (show l=0 ∨ l=1 by omega) with rfl | rfl
  · simp only [seam,inner,extendPair,↓reduceIte,bar,List.length_map]
    refine ⟨a.symm, c.symm,by omega,?_,?_⟩ <;>
      simp only [← c,← w,← a,Nat.pow_zero,Nat.mul_zero,Nat.one_mul,Nat.mul_one] at * <;>
      grind
  · obtain ⟨len,hu,hv⟩ := hh rfl
    have lv := hq.2.2.1.symm.trans len
    simp only [seam,inner,extendPair,Nat.one_ne_zero,↓reduceIte,bar,List.length_map,
      List.length_append]
    refine ⟨a.symm,by omega,by omega,?_,?_⟩ <;>
      simp only [value_append,List.length_map,← c,← w,← a,len,lv,Nat.pow_add,Nat.pow_one,
        Nat.mul_one] at * <;> grind

theorem slide (hb : 1 < b) {p q : Row b} {l r d : Nat} {x y : Word b}
    (h : slip p q l r d) (e : loss x y l) (k : Nat) :
    add hb (amount p k x) = amount q (k+l) y := by
  have mid := matchGap (innerRule hb h) e
  rw [amount,transition hb h.1 mid]
  have := h.2.2.1
  rcases (show l=0 ∨ l=1 by omega) with rfl | rfl
  · rfl
  · simp [amount,num,word,high,low,Pair.wrap,extendPair,inner]

variable (hb : 1 < b)

def shell : Pair b := ⟨[Maximum.top hb],[Maximum.top hb]⟩
def pad : Nat → Word b → Word b
  | 0,z => z
  | k+1,z => (shell hb).wrap (pad k z)

theorem pairValue (x : Word b) :
    ((shell hb).wrap x).length = x.length+2 ∧
    mirrorSum ((shell hb).wrap x) = 2*(b-1)*b*b^x.length + b*mirrorSum x + 2*(b-1) ∧
    value ((shell hb).wrap x) = (b-1)*b*b^x.length+b*value x+(b-1) := by
  refine ⟨by simp [shell,Pair.wrap],?_⟩
  rw [sum_wrap _ _ rfl,val_wrap _ _ rfl]
  change (((b-1)+(b-1))*b^1*b^x.length + mirrorSum x * b^1 + (b-1)+(b-1) = _) ∧
    (((b-1)*b^x.length+value x)*b^1+(b-1) = _)
  simp only [Nat.pow_one]
  grind

theorem protect {x y : Word b} {l : Nat} (hl : l ≤ 1)
    (h : loss x y l) : loss ((shell hb).wrap x) ((shell hb).wrap y) l := by
  have a := pairValue hb x
  have e := pairValue hb y
  refine ⟨by have := h.1; omega,?_⟩
  rw [a.1,a.2.1,e.2.2,Nat.pow_add]
  have hz := h.2
  rw [h.1,Nat.pow_add] at hz ⊢
  have bn : b-1+1=b := by omega
  have f := congrArg (b * ·) hz
  rcases (show l=0 ∨ l=1 by omega) with rfl | rfl <;>
    simp only [Nat.pow_zero,Nat.mul_zero,Nat.mul_one,Nat.one_mul,
      Nat.pow_succ] at f ⊢ <;> grind

theorem usePair (z : Word b) (l : Nat) (hl : l ≤ 1) :
    ∃ y, loss ((shell hb).wrap z) y l := by
  have a := pairValue hb z
  have bound : mirrorSum z+2 ≤ 2*b^z.length := by
    have i := EndpointGrowth.word_bound hb z
    have j := EndpointGrowth.word_bound hb z.reverse
    rw [List.length_reverse] at j
    unfold mirrorSum
    omega
  have bn : b-1+1=b := by omega
  have bn' : b-2+2=b := by omega
  rcases (show l=0 ∨ l=1 by omega) with rfl | rfl
  · have lt : (b-2)*b*b^z.length+b*mirrorSum z+2*(b-1)+1 < b^(z.length+2) := by
      have g := Nat.mul_le_mul_left b bound
      have eq : b^(z.length+2) = (b-2)*b*b^z.length+b*(2*b^z.length) := by
        rw [Nat.pow_succ,Nat.pow_succ]
        grind
      rw [eq]
      rw [Nat.mul_add,Nat.mul_comm b 2] at g
      omega
    obtain ⟨y,hy,vy⟩ := EndpointGrowth.fixed_width hb _ _ lt
    refine ⟨y,by rw [a.1,hy],?_⟩
    rw [a.1,a.2.1,Nat.pow_add,vy,Nat.pow_zero]
    grind
  · have lt : (b-2)*b^z.length+mirrorSum z+1 < b^(z.length+1) := by
      have eq : b^(z.length+1) = (b-2)*b^z.length+2*b^z.length := by
        rw [Nat.pow_succ]; grind
      rw [eq]
      omega
    obtain ⟨y,hy,vy⟩ := EndpointGrowth.fixed_width hb _ _ lt
    refine ⟨y,by rw [a.1,hy],?_⟩
    rw [a.1,a.2.1,Nat.pow_add,vy,Nat.pow_one]
    grind

theorem consume (k l : Nat) (hl : l ≤ 1) (z : Word b) :
    ∃ y, loss (pad hb (k+1) z) (pad hb k y) l := by
  induction k with
  | zero => exact usePair hb z l hl
  | succ k ih =>
    obtain ⟨y,h⟩ := ih
    exact ⟨y,protect hb hl h⟩

theorem shrink (k l : Nat) (hl : l ≤ 1) :
    loss (Maximum.fill hb (k+l)) (Maximum.fill hb k) l := by
  have len i : (Maximum.fill hb i).length=i := List.length_replicate ..
  have sym i : (Maximum.fill hb i).reverse = Maximum.fill hb i := by simp [Maximum.fill]
  have z := Maximum.fill_val hb k
  have t := Maximum.fill_val hb (k+l)
  refine ⟨by rw [len,len],?_⟩
  rw [mirrorSum,sym,len,Nat.pow_add]
  rw [Nat.pow_add] at t
  have bn : b-1+1=b := by omega
  rcases (show l=0 ∨ l=1 by omega) with rfl | rfl <;>
    simp only [Nat.pow_zero,Nat.pow_one] at t ⊢ <;> grind

def follows (target : Row b) : Row b → List (Action b) → Bool
  | p,[] => decide (p = target)
  | p,a::as => decide (slip p a.next a.g a.r a.d) && follows target a.next as

def gain (path : List (Action b)) := (path.map Action.g).sum

def safe (x t : Nat) := ∀ i, i < t →
  iterate hb x i ≠ Ordinary.rev b (iterate hb x i)

variable {p q : Row b} {path : List (Action b)}

theorem onePass (h : follows q p path = true) (k m : Nat) (z : Word b) :
    (∃ y, iterate hb (amount p k (pad hb (m+path.length) z)) path.length =
          amount q (k+gain path) (pad hb m y)) ∧
    safe hb (amount p k (pad hb (m+path.length) z)) path.length := by
  induction path generalizing p k z with
  | nil =>
    simp only [follows,decide_eq_true_eq] at h
    subst p
    exact ⟨⟨z,rfl⟩,fun i hi => by simp at hi⟩
  | cons a es ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨y,hy⟩ := consume hb (m+es.length) a.g h.1.2.2.1 z
    obtain ⟨⟨u,hu⟩,hs⟩ := ih h.2 (k+a.g) y
    rw [List.length_cons,Nat.add_succ]
    constructor
    · refine ⟨u,?_⟩
      rw [iterate,slide hb h.1 hy,hu]
      simp [gain,Nat.add_assoc]
    · intro i hi
      cases i with
      | zero => exact distinct hb h.1.1.1 h.1.2.1 _ _
      | succ i =>
        rw [iterate,slide hb h.1 hy]
        exact hs i (by omega)

theorem purePass (h : follows q p path = true) (k m : Nat) :
    iterate hb (amount p k (Maximum.fill hb (m+gain path))) path.length =
    amount q (k+gain path) (Maximum.fill hb m) := by
  induction path generalizing p k with
  | nil =>
    simp only [follows,decide_eq_true_eq] at h
    subst p; rfl
  | cons a es ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := shrink hb (m+gain es) a.g h.1.2.2.1
    have eq : gain (a::es) = a.g+gain es := by simp [gain]
    rw [eq,show m+(a.g+gain es)=m+gain es+a.g by omega,List.length_cons,iterate,
        slide hb h.1 e,ih h.2,Nat.add_assoc k]

theorem visits (h : follows p p path = true) (k n m : Nat) (z : Word b) :
    (∃ y, iterate hb (amount p k (pad hb (m+n*path.length) z)) (n*path.length) =
          amount p (k+n*gain path) (pad hb m y)) ∧
    safe hb (amount p k (pad hb (m+n*path.length) z)) (n*path.length) := by
  induction n generalizing k z with
  | zero => exact ⟨⟨z,by simp [iterate]⟩,by simp [safe]⟩
  | succ n ih =>
    obtain ⟨⟨y,hy⟩,hs⟩ := onePass hb h k (m+n*path.length) z
    obtain ⟨⟨u,hu⟩,ht⟩ := ih (k+gain path) y
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc m]
    constructor
    · refine ⟨u,?_⟩
      rw [Nat.add_comm (n*path.length) path.length,iterate_sum,hy,hu,
          show k+gain path+n*gain path=k+(n*gain path+gain path) by omega]
    · intro i hi
      by_cases small : i < path.length
      · exact hs i small
      rw [show i=path.length+(i-path.length) by omega,iterate_sum,hy]
      exact ht _ (by omega)

theorem pureRun (h : follows p p path = true) (k m j : Nat) (hj : j*gain path ≤ m) :
    Ordinary.orbit b (amount p k (Maximum.fill hb m)) (j*path.length) =
    amount p (k+j*gain path) (Maximum.fill hb (m-j*gain path)) := by
  induction j with
  | zero => simp [Ordinary.orbit]
  | succ j ih =>
    rw [Nat.succ_mul] at hj
    rw [Nat.succ_mul,Nat.succ_mul,Ordinary.orbit_eq hb,iterate_sum,
        ← Ordinary.orbit_eq hb _ (j*path.length),ih (by omega),
        show m-j*gain path=m-(j*gain path+gain path)+gain path by omega,purePass hb h,
        Nat.add_assoc k]

theorem protectedRun (leg : p.good) (asym : p.h ≠ p.l.reverse)
    (h : follows p p path = true) (k n : Nat) (z : Word b) :
    let x := amount p k (pad hb (n*path.length) z)
    0 < x ∧ (∀ j, j ≤ n → Agree hb k x (Ordinary.orbit b x (j*path.length))) ∧
    ∀ t, t ≤ n*path.length → Ordinary.orbit b x t ≠ Ordinary.rev b (Ordinary.orbit b x t) := by
  refine ⟨(actual hb leg _ _).1,?_,?_⟩
  · intro j hj
    have a := visits hb h k j ((n-j)*path.length) z
    rw [show (n-j)*path.length+j*path.length=n*path.length by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right path.length hj; omega] at a
    obtain ⟨y,hy⟩ := a.1
    rw [Ordinary.orbit_eq hb,hy]
    obtain ⟨v,hv⟩ := more p k (j*gain path) ((inner p).wrap (pad hb ((n-j)*path.length) y))
    unfold amount num
    rw [hv]
    exact agreement hb leg k 0 _ v
  · intro t ht
    rw [Ordinary.orbit_eq hb]
    have a := visits hb h k n 0 z
    rw [Nat.zero_add] at a
    rcases Nat.lt_or_eq_of_le ht with small | rfl
    · exact a.2 t small
    obtain ⟨y,hy⟩ := a.1
    rw [hy]
    exact distinct hb leg asym _ _

/- A second kind of exterior can spend one guard block per addition.
   It requires no hypothesis at all on the middle word. -/
def mismatches : List (Action b) → Bool
  | [] => true
  | a::es => decide (a.next.h ≠ a.next.l.reverse) && mismatches es

theorem freePass (h : chain q p path = true) (e : p.h ≠ p.l.reverse)
    (h' : mismatches path = true) (k : Nat) (z : Word b) :
    safe hb (num p (k+path.length) z) path.length := by
  induction path generalizing p z with
  | nil => simp [safe]
  | cons a es ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [mismatches,Bool.and_eq_true,decide_eq_true_eq] at h'
    obtain ⟨y,hy⟩ := freeStep hb h.1 (k+es.length) z
    rw [List.length_cons,Nat.add_succ]
    intro i hi
    cases i with
    | zero => exact distinct hb h.1.1.1 e _ _
    | succ i =>
      rw [iterate,hy]
      exact ih h.2 h'.1 h'.2 y i (by omega)

theorem freeSafe (leg : p.good) (e : p.h ≠ p.l.reverse) (h : chain p p path = true)
    (h' : mismatches path = true) (k n : Nat) (z : Word b) :
    ∀ t, t ≤ n*path.length →
      iterate hb (num p (k+n*path.length) z) t ≠
      Ordinary.rev b (iterate hb (num p (k+n*path.length) z) t) := by
  induction n generalizing z with
  | zero =>
    intro t ht
    rw [show t=0 by omega,iterate]
    exact distinct hb leg e _ _
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc k]
    intro t ht
    by_cases small : t < path.length
    · exact freePass hb h e h' (k+n*path.length) z t small
    obtain ⟨y,hy⟩ := EndPattern.run hb h (k+n*path.length) z
    rw [show t=path.length+(t-path.length) by omega,iterate_sum,hy]
    exact ih y _ (by omega)

theorem freeRun (leg : p.good) (e : p.h ≠ p.l.reverse) (h : chain p p path = true)
    (h' : mismatches path = true) (k n : Nat) (z : Word b) :
    let x := num p (k+n*path.length) z
    0 < x ∧ (∀ j, j ≤ n → Agree hb k x (Ordinary.orbit b x (j*path.length))) ∧
    ∀ t, t ≤ n*path.length → Ordinary.orbit b x t ≠ Ordinary.rev b (Ordinary.orbit b x t) := by
  obtain ⟨i,j⟩ := many hb leg (period hb h) k n z
  refine ⟨i,j,?_⟩
  intro t ht
  rw [Ordinary.orbit_eq hb]
  exact freeSafe hb leg e h h' k n z t ht

end SlidingEnds
