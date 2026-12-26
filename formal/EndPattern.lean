import EndAgreement

/-!
End patterns at any radix. The equations of EndFrames, EndStep and
EndReturns are specialized to decimal there. Here the width and carry
certificates are uniform in the base, with the agreement of EndAgreement.
-/
namespace EndPattern
open Coded EndAgreement
variable {β : Nat}

section
structure Row (β : Nat) where
  h : Word β
  u : Word β
  v : Word β
  l : Word β

def Row.good (p : Row β) : Prop :=
  0 < lead p.h ∧ p.h.length = p.l.length ∧ p.u.length = p.v.length ∧
  0 < p.u.length

instance (p : Row β) : Decidable p.good := by unfold Row.good; infer_instance

def high (p : Row β) : Nat → Word β
  | 0 => p.h
  | k+1 => high p k ++ p.u

def low (p : Row β) : Nat → Word β
  | 0 => p.l
  | k+1 => p.v ++ low p k

def surround (p : Row β) (z : Word β) := p.u ++ z ++ p.v
def word (p : Row β) (k : Nat) (z : Word β) := high p k ++ z ++ low p k
def num (p : Row β) (k : Nat) (z : Word β) := value (word p k z)

variable {p q : Row β} {r g d : Nat}

theorem lengths (leg : p.good) (k : Nat) :
    (high p k).length = p.h.length + p.u.length*k ∧
    (low p k).length = p.h.length + p.u.length*k ∧
    0 < lead (high p k) := by
  obtain ⟨first,w,h,_⟩ := leg
  induction k with
  | zero => simp [high,low,w,first]
  | succ k ih =>
    rw [high,low,List.length_append,List.length_append,ih.1,ih.2.1,Nat.mul_succ]
    exact ⟨by omega,by omega,lead_append _ _ ih.2.2⟩

theorem actual (hb : 1 < β) (leg : p.good) (k : Nat) (z : Word β) :
    0 < num p k z ∧ (digits hb (num p k z)).reverse = word p k z := by
  have h := (lengths leg k).2.2
  have pos : 0 < lead (word p k z) := lead_append _ _ (lead_append _ _ h)
  have spec := correct hb _ pos
  refine ⟨?_,by rw [num,spec.2,List.reverse_reverse]⟩
  have nonempty : word p k z ≠ [] := by intro eq; simp [eq,lead] at pos
  have hlen : (word p k z).length ≠ 0 := fun he => nonempty (List.length_eq_zero_iff.mp he)
  exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hlen) spec.1

theorem more (p : Row β) (k t : Nat) (z : Word β) :
    ∃ m, word p (k+t) z = word p k m := by
  induction t generalizing z with
  | zero => exact ⟨z,rfl⟩
  | succ t ih =>
    obtain ⟨m,eq⟩ := ih (surround p z)
    exact ⟨m,by rw [← eq]; simp [word,high,low,surround]⟩

theorem distinct (hb : 1 < β) (leg : p.good) (asym : p.h ≠ p.l.reverse)
    (k : Nat) (z : Word β) : num p k z ≠ Ordinary.rev β (num p k z) := by
  intro h
  have a := (Ordinary.palindrome hb _).mp h
  have eq := (actual hb leg k z).2
  rw [eq] at a
  have b := congrArg List.reverse a
  rw [eq] at b
  obtain ⟨y,hy⟩ := more p 0 k z
  rw [Nat.zero_add] at hy
  rw [hy] at b
  apply asym
  simp only [word,high,low,List.reverse_append,List.append_assoc] at b
  exact List.append_inj_left b (by rw [List.length_reverse,leg.2.1])

theorem agreement (hb : 1 < β) (leg : p.good) (k t : Nat) (x y : Word β) :
    Agree hb k (num p (k+t) x) (num p k y) := by
  obtain ⟨z,eq⟩ := more p k t x
  have l := lengths leg k
  have := Nat.mul_le_mul_right k leg.2.2.2
  refine ⟨high p k,low p k,z,y,?_,by rw [l.1,l.2.1],?_,(actual hb leg k y).2⟩
  · rw [l.1]; omega
  · rw [(actual hb leg _ x).2,eq]; rfl

def out (p q : Row β) (g r d k : Nat) : Prop :=
  value (high p k) + value (low p k).reverse + 1 = β^g * value (high q k) + r ∧
  value (low p k) + value (high p k).reverse =
    value (low q k) + β^(low p k).length*d

instance (p q : Row β) (g r d k : Nat) : Decidable (out p q g r d k) := by
  unfold out; infer_instance

def link (p q : Row β) (g r d : Nat) : Prop :=
  p.good ∧ q.good ∧ p.h.length = q.h.length ∧ p.u.length = q.u.length ∧
  out p q g r d 0 ∧ out p q g r d 1

instance (p q : Row β) (g r d : Nat) : Decidable (link p q g r d) := by
  unfold link; infer_instance

private theorem advance (x y u v a b B s r : Nat)
    (e : x+1=s*y+r) (e0 : u+1=s*v+r)
    (e1 : u*B+a+1=s*(v*B+b)+r) :
    x*B+a+1=s*(y*B+b)+r := by grind

private theorem inside (a b t B d : Nat) (pos : 0 < t)
    (x y : Nat) (e : x = y+t*d) (e' : a*t+x = b*t+y+B*t*d) :
    a+d = b+B*d := by
  apply Nat.mul_left_cancel pos
  grind

theorem extend (hb : 1 < β) (e : link p q g r d) (k : Nat) : out p q g r d k := by
  obtain ⟨hp,hq,w,u,e0,e1⟩ := e
  have v := hp.2.2.1
  have h k : (low q k).length = (low p k).length := by
    rw [(lengths hq k).2.1,(lengths hp k).2.1,w,u]
  have hh k : (high p k).length = (low p k).length := by
    rw [(lengths hp k).1,(lengths hp k).2.1]
  induction k with
  | zero => exact e0
  | succ k ih =>
    have aux j := (show out p q g r d (j+1) ↔
        ((value (high p j)+value (low p j).reverse)*β^p.u.length +
          (value p.u+value p.v.reverse)+1 =
          β^g*(value (high q j)*β^p.u.length+value q.u)+r) ∧
        ((value p.v+value p.u.reverse)*β^(low p j).length +
          (value (low p j)+value (high p j).reverse) =
          value q.v*β^(low p j).length+value (low q j) +
          β^p.u.length*β^(low p j).length*d) from by
      simp only [out,high,low,List.reverse_append,value_append,List.length_reverse,
        List.length_append,Nat.pow_add,h,hh,← v,← u]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> grind)
    rw [aux] at e1 ⊢
    have re := inside _ _ _ _ _ (Nat.pow_pos (by omega)) _ _ e0.2 e1.2
    exact ⟨advance _ _ _ _ _ _ _ _ _ ih.1 e0.1 e1.1,by have := ih.2; grind⟩
end

section
variable {p q : Row β} {g r d : Nat} {m n : Word β}

def middle (m n : Word β) (g r d : Nat) : Prop :=
  n.length = m.length+g ∧
  value m + value m.reverse + r*β^m.length + d = value n + β^m.length

instance (m n : Word β) (g r d : Nat) : Decidable (middle m n g r d) := by
  unfold middle; infer_instance

private theorem assemble (a b c e f i j l r d t s z : Nat)
    (hi : a+b+1=s*c+r) (lo : e+f=i+t*d) (mid : j+r*z+d=l+z) :
    (a*z*t+e)+(b*z*t+f)+j*t = c*(z*s)*t+l*t+i := by grind

theorem transition (hb : 1 < β) (e : link p q g r d) (ok : middle m n g r d) (k : Nat) :
    add hb (num p k m) = num q k n := by
  have a := (lengths e.1 k)
  have h := (lengths e.2.1 k)
  have hh : (high p k).length = (low p k).length := by rw [a.1,a.2.1]
  have l : (low q k).length = (low p k).length := by
    rw [h.2.1,a.2.1,e.2.2.1,e.2.2.2.1]
  have t := extend hb e k
  have eq := assemble _ _ _ _ _ _ _ _ _ _ _ _ _ t.1 t.2 ok.2
  have spec := (actual hb e.1 k m).2
  have rev := congrArg List.reverse spec
  rw [List.reverse_reverse] at rev
  rw [add,rev]
  simp only [num,word,value_append,List.reverse_append,List.length_reverse,
    List.length_append,hh,l,ok.1,Nat.pow_add]
  grind

def free (p q : Row β) (g r d : Nat) : Prop :=
  link p q g r d ∧ d ≤ 1 ∧
  β^p.u.length ≤ value p.u + value p.v.reverse + r*β^p.u.length ∧
  value p.u + value p.v.reverse + r*β^p.u.length + 2 ≤
    (β^g+1)*β^p.u.length

instance (p q : Row β) (g r d : Nat) : Decidable (free p q g r d) := by
  unfold free; infer_instance

private theorem bound (a b c e h j r d B P s : Nat)
    (low : B ≤ a+b+r*B) (high : a+b+r*B+2 ≤ (s+1)*B)
    (hd : d ≤ 1) (hc : c < B) (he : e < B) (hh : h < P) (hj : j < P) :
    let T := (a*P+h)*B+c+((b*P+j)*B+e)+r*(B*P*B)+d
    B*P*B ≤ T ∧ T < B*P*B*s+B*P*B := by
  have f := Nat.mul_le_mul_right (P*B) low
  have g := Nat.mul_le_mul_right (P*B) high
  have h₁ := Nat.mul_le_mul_right B (show h+1 ≤ P from hh)
  have h₂ := Nat.mul_le_mul_right B (show j+1 ≤ P from hj)
  simp only
  constructor <;> grind

theorem fit (hb : 1 < β) (e : free p q g r d) (z : Word β) :
    ∃ y, middle (surround p z) y g r d := by
  obtain ⟨leg,hd,lo,hi⟩ := e
  have hv := leg.1.2.2.1
  have hh := EndpointGrowth.word_bound hb p.v
  have hu := EndpointGrowth.word_bound hb p.u.reverse
  have hz := EndpointGrowth.word_bound hb z.reverse
  rw [← hv] at hh
  rw [List.length_reverse] at hu hz
  have b := bound _ _ _ _ _ _ _ _ _ _ _ lo hi hd hh hu
    (EndpointGrowth.word_bound hb z) hz
  let m := surround p z
  let T := value m + value m.reverse + r*β^m.length+d
  have eq : β^m.length ≤ T ∧ T < β^m.length*β^g+β^m.length := by
    simp only [m,T,surround,value_append,List.reverse_append,List.length_reverse,
      List.length_append,← hv,Nat.pow_add]
    simp only at b
    constructor <;> grind
  have small : T-β^m.length < β^(m.length+g) := by rw [Nat.pow_add]; omega
  obtain ⟨y,ly,vy⟩ := EndpointGrowth.fixed_width hb _ _ small
  refine ⟨y,ly,?_⟩
  rw [vy]
  exact (Nat.sub_add_cancel eq.1).symm

theorem freeStep (hb : 1 < β) (e : free p q g r d) (k : Nat) (z : Word β) :
    ∃ y, add hb (num p (k+1) z) = num q k y := by
  obtain ⟨y,hy⟩ := fit hb e z
  refine ⟨y,?_⟩
  have h : num p (k+1) z = num p k (surround p z) := by
    simp [num,word,high,low,surround]
  rw [h,transition hb e.1 hy]
end

section
deriving instance DecidableEq for Row

structure Action (β : Nat) where
  g : Nat
  r : Nat
  d : Nat
  next : Row β

def chain (first : Row β) : Row β → List (Action β) → Bool
  | p,[] => decide (p = first)
  | p,e::es => decide (free p e.next e.g e.r e.d) && chain first e.next es

def Loop (hb : 1 < β) (p : Row β) (h : Nat) : Prop :=
  ∀ k z, ∃ y, iterate hb (num p (k+h) z) h = num p k y

variable {first p : Row β} {h : Nat}

theorem run (hb : 1 < β) {es : List (Action β)} (path : chain first p es = true) (k : Nat) (z : Word β) :
    ∃ y, iterate hb (num p (k+es.length) z) es.length = num first k y := by
  induction es generalizing p z with
  | nil =>
    simp only [chain,decide_eq_true_eq] at path
    subst p
    exact ⟨z,rfl⟩
  | cons a es ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    obtain ⟨z',eq⟩ := freeStep hb path.1 (k+es.length) z
    rw [List.length_cons,Nat.add_succ,iterate,eq]
    exact ih path.2 z'

theorem period (hb : 1 < β) {es : List (Action β)} (path : chain p p es = true) :
    Loop hb p es.length := run hb path

theorem times (hb : 1 < β) (hp : Loop hb p h) (k n : Nat) (z : Word β) :
    ∃ y, iterate hb (num p (k+n*h) z) (n*h) = num p k y := by
  induction n generalizing z with
  | zero => exact ⟨z,by simp [iterate]⟩
  | succ n ih =>
    obtain ⟨x,e⟩ := hp (k+n*h) z
    rw [Nat.succ_mul,← Nat.add_assoc,
      show n*h+h = h+n*h by omega,iterate_sum,e]
    exact ih x

theorem many (hb : 1 < β) (leg : p.good) (hp : Loop hb p h) (k n : Nat) (z : Word β) :
    let x := num p (k+n*h) z
    0 < x ∧ ∀ j, j ≤ n → Agree hb k x (Ordinary.orbit β x (j*h)) := by
  refine ⟨(actual hb leg _ _).1,?_⟩
  intro j hj
  have eq : k+n*h = k+(n-j)*h+j*h := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right h hj
    omega
  obtain ⟨u,e⟩ := times hb hp (k+(n-j)*h) j z
  rw [← eq] at e
  rw [Ordinary.orbit_eq hb,e]
  obtain ⟨x,a⟩ := more p k (n*h) z
  obtain ⟨y,b⟩ := more p k ((n-j)*h) u
  change Agree hb k (value (word ..)) (value (word ..))
  rw [a,b]
  exact agreement hb leg k 0 x y

end

end EndPattern
