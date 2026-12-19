import Ordinary

/-!
A checker for reverse-and-add families with two growing constant runs.
All computations for individual witnesses reduce on natural numbers.
The proofs below give the digit semantics of these computations.
-/
namespace RunCertificate
open Coded Ordinary

variable {b : Nat}

/-- Reverse exactly 2^d digits, including zero padding. -/
def splitReverse (b : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d+1, x =>
    let p := b^(2^d)
    splitReverse b d (x%p) * p + splitReverse b d (x/p)

theorem split_correct (hb : 1 < b) (d : Nat) (w : Word b) (hw : w.length = 2^d) :
    splitReverse b d (value w) = value w.reverse := by
  induction d generalizing w with
  | zero =>
    match w with
    | [] => simp at hw
    | [a] => rfl
    | a :: c :: rest => simp at hw
  | succ d ih =>
    let x := w.take (2^d)
    let y := w.drop (2^d)
    rw [Nat.pow_succ] at hw
    have hx : x.length = 2^d := by rw [List.length_take]; omega
    have hy : y.length = 2^d := by rw [List.length_drop]; omega
    have join : w = x ++ y := (List.take_append_drop ..).symm
    have lt := EndpointGrowth.word_bound hb y
    rw [hy] at lt
    have pos := Nat.pow_pos (n:=2^d) (by omega : 0 < b)
    rw [splitReverse, join, value_append, hy, Nat.mul_comm (value x), Nat.add_comm _ (value y),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
        Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add,
        ih _ hy, ih _ hx, List.reverse_append, value_append, List.length_reverse, hx]

def fixedReverse (b d w x : Nat) :=
  splitReverse b d x / b^(2^d-w)

theorem zeros (k : Nat) (e : Fin b) (he : e.val = 0) :
    value (List.replicate k e) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change value ([e] ++ _) = 0
    rw [value_append, show value [e] = 0 by simp [value,fromLow,he],ih, Nat.zero_mul]

theorem fixed_correct (hb : 1 < b) {w d : Nat} (wide : w ≤ 2^d)
    (x : Word b) (len : x.length = w) :
    fixedReverse b d w (value x) = value x.reverse := by
  let z : Fin b := ⟨0,by omega⟩
  let a := List.replicate (2^d-w) z
  have size : a.length = 2^d-w := List.length_replicate ..
  have full : (a ++ x).length = 2^d := by rw [List.length_append,size,len]; omega
  have zero : value a = 0 := zeros _ z rfl
  have eq := split_correct hb d (a ++ x) full
  rw [value_append, zero, Nat.zero_mul, Nat.zero_add, List.reverse_append, value_append,
      List.length_reverse, size, show a.reverse = a by simp [a], zero, Nat.add_zero] at eq
  rw [fixedReverse,eq,Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]

/-- Nonnegative coefficients in u = b^k - 1. -/
structure Quad where
  low : Nat
  mid : Nat
  high : Nat
  deriving DecidableEq

def Quad.eval (q : Quad) (u : Nat) := q.low + q.mid*u + q.high*u*u

def Quad.plus (q r : Quad) : Quad := ⟨q.low+r.low,q.mid+r.mid,q.high+r.high⟩

def Quad.shift (q : Quad) (b h : Nat) : Quad :=
  let p := b^h
  let v := p-1
  ⟨q.eval v, (q.mid+2*q.high*v)*p, q.high*p*p⟩

theorem Quad.add_eval (q r : Quad) (u : Nat) :
    (q.plus r).eval u = q.eval u + r.eval u := by
  simp only [plus,eval]
  grind

theorem Quad.shift_eval (q : Quad) (hb : 1 < b) (k h : Nat) :
    (q.shift b h).eval (b^k-1) = q.eval (b^(k+h)-1) := by
  have hv : b^h-1+1 = b^h := Nat.sub_add_cancel (Nat.pow_pos (by omega))
  have hu : b^k-1+1 = b^k := Nat.sub_add_cancel (Nat.pow_pos (by omega))
  have a : b^h-1+b^h*(b^k-1) = b^(k+h)-1 := by
    rw [Nat.pow_add]
    have e : b^h-1+b^h*(b^k-1)+1 = b^k*b^h := by
      calc
        _ = (b^h-1+1)+b^h*(b^k-1) := by omega
        _ = b^h*(b^k-1+1) := by rw [hv]; grind
        _ = _ := by rw [hu,Nat.mul_comm]
    omega
  rw [← a]
  simp only [shift,eval]
  grind

/-- Equal-width ends of width w. The center has length l.
The two independent repeated digits are r and s. The parameters
d and e bound the recursion depth on ends and center. -/
structure Row where
  w : Nat
  d : Nat
  l : Nat
  e : Nat
  x : Nat
  r : Nat
  z : Nat
  s : Nat
  y : Nat

def Row.turn (p : Row) (b : Nat) : Row :=
  ⟨p.w,p.d,p.l,p.e, fixedReverse b p.d p.w p.y, p.s,
   fixedReverse b p.e p.l p.z, p.r, fixedReverse b p.d p.w p.x⟩

/-- (b-1) times the value with k inserted pairs. -/
def Row.poly (p : Row) (b : Nat) : Quad :=
  let t := b^p.w
  let u := b^p.l
  let v := (b-1)*(p.x*u+p.z)
  let h := ((b-1)*p.x+p.r)*u
  ⟨v*t+(b-1)*p.y, (v+h+p.s)*t, h*t⟩

def Row.num (p : Row) (b k : Nat) := (p.poly b).eval (b^k-1)/(b-1)

def Row.legal (p : Row) (b : Nat) : Prop :=
  0 < p.w ∧ p.w ≤ 2^p.d ∧ p.l ≤ 2^p.e ∧
  b^(p.w-1) ≤ p.x ∧ p.x < b^p.w ∧ p.z < b^p.l ∧ p.y < b^p.w ∧
  p.r < b ∧ p.s < b ∧ p.x ≠ fixedReverse b p.d p.w p.y

instance (p : Row) (b : Nat) : Decidable (p.legal b) := by
  unfold Row.legal
  infer_instance

theorem rep_value (hb : 1 < b) (k : Nat) (c : Fin b) :
    (b-1)*value (List.replicate k c) = c.val*(b^k-1) := by
  induction k with
  | zero => simp [value,fromLow]
  | succ k ih =>
    rw [List.replicate_succ]
    change (b-1)*value ([c] ++ _) = _
    rw [value_append, show value [c] = c.val by simp [value,fromLow],
        List.length_replicate,Nat.mul_add,ih,Nat.pow_succ]
    have e : (b-1)*b^k + (b^k-1) = b^k*b-1 := by
      have h : 1 ≤ b^k := Nat.pow_pos (by omega)
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm b]
      have := Nat.mul_le_mul_left (b^k) (show 1 ≤ b by omega)
      omega
    rw [← e]
    grind

def word (x z y : Word b) (r s : Fin b) (k : Nat) : Word b :=
  (((x ++ List.replicate k r) ++ z) ++ List.replicate k s) ++ y

theorem reverse_word (x z y : Word b) (r s : Fin b) (k : Nat) :
    (word x z y r s k).reverse = word y.reverse z.reverse x.reverse s r k := by
  simp [word,List.append_assoc]

theorem evaluate (hb : 1 < b) (p : Row) (x z y : Word b) (r s : Fin b)
    (hx : value x = p.x) (hz : value z = p.z) (hy : value y = p.y)
    (hr : r.val = p.r) (hs : s.val = p.s) (lz : z.length = p.l)
    (ly : y.length = p.w) (k : Nat) :
    (p.poly b).eval (b^k-1) = (b-1)*value (word x z y r s k) := by
  have u : b^k-1+1 = b^k := Nat.sub_add_cancel (Nat.pow_pos (by omega))
  have f (n : Nat) (i : Fin b) :
      (b-1)*(n*b^k + value (List.replicate k i)) =
      (b-1)*n*(b^k-1+1) + i.val*(b^k-1) := by
    rw [Nat.mul_add,rep_value hb,u,Nat.mul_assoc]
  have g (n m l : Nat) : (b-1)*(n*l+m) = (b-1)*n*l+(b-1)*m := by grind
  simp only [word, value_append, List.length_replicate, lz, ly, hx, hy, hz]
  rw [g, f, g, f, hr, hs]
  simp only [Row.poly,Quad.eval]
  grind

theorem leading (hb : 1 < b) (x : Word b) (hx : 0 < x.length)
    (big : b^(x.length-1) ≤ value x) : 0 < lead x := by
  match x with
  | [] => simp at hx
  | a :: t =>
    change b^((a::t).length-1) ≤ value ([a] ++ t) at big
    rw [List.length_cons,Nat.add_sub_cancel,value_append,
        show value [a] = a.val by simp [value,fromLow]] at big
    have := EndpointGrowth.word_bound hb t
    have pos : a.val ≠ 0 := by intro h; rw [h,Nat.zero_mul] at big; omega
    simpa [lead] using Nat.pos_of_ne_zero pos

theorem meaning (hb : 1 < b) {p : Row} (ok : p.legal b) (k : Nat) :
    0 < p.num b k ∧ p.num b k ≠ rev b (p.num b k) ∧
    (p.poly b).eval (b^k-1) = (b-1)*p.num b k ∧
    ((p.turn b).poly b).eval (b^k-1) = (b-1)*rev b (p.num b k) := by
  obtain ⟨pos,wide,wide',big,hx,hz,hy,hr,hs,diff⟩ := ok
  obtain ⟨x,lx,vx⟩ := EndpointGrowth.fixed_width hb p.w p.x hx
  obtain ⟨z,lz,vz⟩ := EndpointGrowth.fixed_width hb p.l p.z hz
  obtain ⟨y,ly,vy⟩ := EndpointGrowth.fixed_width hb p.w p.y hy
  let r : Fin b := ⟨p.r,hr⟩
  let s : Fin b := ⟨p.s,hs⟩
  have hw := evaluate hb p x z y r s vx vz vy rfl rfl lz ly k
  have eq : p.num b k = value (word x z y r s k) := by
    rw [Row.num,hw,Nat.mul_comm,Nat.mul_div_cancel _ (by omega)]
  have first : 0 < lead x := leading hb _ (by omega) (by rwa [lx,vx])
  have front : 0 < lead (word x z y r s k) := by
    unfold word
    exact lead_append _ _ (lead_append _ _ (lead_append _ _ (lead_append _ _ first)))
  have len : 0 < (word x z y r s k).length := by simp only [word,List.length_append]; omega
  have fx := fixed_correct hb wide x lx
  have fy := fixed_correct hb wide y ly
  have fz := fixed_correct hb wide' z lz
  rw [vx] at fx
  rw [vy] at fy
  rw [vz] at fz
  obtain ⟨lower,digs⟩ := correct hb _ front
  rw [eq, reversal hb, digs]
  refine ⟨by omega,?_,hw,?_⟩
  · intro he
    have same : word x z y r s k = (word x z y r s k).reverse := by
      have pal := (palindrome hb (value (word x z y r s k))).mp (by
        rw [reversal hb,digs]; exact he)
      simpa only [digs,List.reverse_reverse] using pal.symm
    rw [reverse_word] at same
    simp only [word,List.append_assoc] at same
    have words : x = y.reverse := List.append_inj_left same (by simp [ly,lx])
    exact diff (by rw [fy,← words,vx])
  · rw [reverse_word]
    exact evaluate hb (p.turn b) _ _ _ s r fy.symm fz.symm fx.symm rfl rfl
      (by simp [Row.turn,lz]) (by simp [Row.turn,lx]) k

def Follows (b h : Nat) (p q : Row) : Prop :=
  (p.poly b).plus ((p.turn b).poly b) = (q.poly b).shift b h

instance (b h : Nat) (p q : Row) : Decidable (Follows b h p q) := by
  unfold Follows
  infer_instance

theorem follows (hb : 1 < b) {h : Nat} {p q : Row} (hp : p.legal b) (hq : q.legal b)
    (edge : Follows b h p q) (k : Nat) : add hb (p.num b k) = q.num b (k+h) := by
  have a := meaning hb hp k
  have c := meaning hb hq (k+h)
  have eq := congrArg (fun f => Quad.eval f (b^k-1)) edge
  rw [Quad.add_eval,Quad.shift_eval _ hb,a.2.2.1,a.2.2.2,c.2.2.1,← Nat.mul_add] at eq
  rw [add, ← reversal hb]
  exact Nat.mul_left_cancel (by omega) eq

/-- The last phase grows each repeated run by h more digits. -/
def chain (b h : Nat) (first : Row) : Row → List Row → Bool
  | x, [] => decide (x.legal b) && decide (Follows b h x first)
  | x, y :: rest =>
    decide (x.legal b) && decide (Follows b 0 x y) && chain b h first y rest

variable {first x : Row} {h : Nat} {xs : List Row}

theorem legal (path : chain b h first x xs = true) : x.legal b := by
  cases xs <;> simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
  · exact path.1
  · exact path.1.1

theorem traverse (hb : 1 < b) (start : first.legal b)
    (path : chain b h first x xs = true) (k : Nat) :
    iterate hb (x.num b k) (xs.length+1) = first.num b (k+h) ∧
    ∀ t, t ≤ xs.length →
      let u := iterate hb (x.num b k) t
      u ≠ rev b u := by
  induction xs generalizing x with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    refine ⟨follows hb path.1 start path.2 k,?_⟩
    intro t ht
    rw [show t = 0 by simpa using ht]
    exact (meaning hb path.1 k).2.1
  | cons y ys ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    obtain ⟨ret,safe⟩ := ih path.2
    have step := follows hb path.1.1 (legal path.2) path.1.2 k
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

theorem checked (hb : 1 < b) (path : chain b h first first xs = true) (k : Nat) :
    Lychrel hb (first.num b k) := by
  apply (equivalence hb _).mpr
  refine ⟨(meaning hb (legal path) k).1,?_⟩
  intro t
  rw [orbit_eq hb]
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    obtain ⟨ret,safe⟩ := traverse hb (legal path) path k
    by_cases small : t ≤ xs.length
    · exact safe t small
    have eq : iterate hb (first.num b k) t =
        iterate hb (first.num b (k+h)) (t-(xs.length+1)) := by
      rw [← ret, ← iterate_sum,Nat.add_sub_of_le (by omega)]
    rw [eq]
    exact ih _ (by omega) _

theorem prior (hb : 1 < b) {x y : Nat}
    (good : 0 < x ∧ x ≠ rev b x ∧ x + rev b x = y) (later : Lychrel hb y) :
    Lychrel hb x := by
  apply (equivalence hb _).mpr
  refine ⟨good.1,?_⟩
  intro t
  cases t with
  | zero => exact good.2.1
  | succ t =>
    rw [orbit_eq hb,iterate,add,← reversal hb,good.2.2,← orbit_eq hb]
    exact ((equivalence hb _).mp later).2 t

#print axioms RunCertificate.split_correct
#print axioms RunCertificate.fixed_correct
#print axioms RunCertificate.meaning
#print axioms RunCertificate.traverse
#print axioms RunCertificate.checked
#print axioms RunCertificate.prior

end RunCertificate
