import Ordinary

/-!
Two words may have identical long ends even when the center grows.
Rows below store two outside words and two blocks to repeat immediately
inside them. The natural number r encodes the signed high offset r - 1.
-/
namespace EndFrames
open Coded
abbrev W := Word 10
abbrev ten : 1 < 10 := by decide

structure Row where
  h : W
  u : W
  v : W
  l : W

def Row.good (p : Row) : Prop :=
  0 < lead p.h ∧ p.h.length = p.l.length ∧ p.u.length = p.v.length ∧
  0 < p.u.length

instance (p : Row) : Decidable p.good := by unfold Row.good; infer_instance

def high (p : Row) : Nat → W
  | 0 => p.h
  | k+1 => high p k ++ p.u

def low (p : Row) : Nat → W
  | 0 => p.l
  | k+1 => p.v ++ low p k

def surround (p : Row) (z : W) := p.u ++ z ++ p.v
def word (p : Row) (k : Nat) (z : W) := high p k ++ z ++ low p k
def num (p : Row) (k : Nat) (z : W) := value (word p k z)

def Agree (d x y : Nat) : Prop :=
  ∃ a c m n : W, d ≤ a.length ∧ a.length = c.length ∧
    (digits ten x).reverse = a ++ m ++ c ∧ (digits ten y).reverse = a ++ n ++ c

variable {p q : Row} {r g d : Nat}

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

theorem actual (leg : p.good) (k : Nat) (z : W) :
    0 < num p k z ∧ (digits ten (num p k z)).reverse = word p k z := by
  have h := (lengths leg k).2.2
  have pos : 0 < lead (word p k z) := lead_append _ _ (lead_append _ _ h)
  have spec := correct ten _ pos
  refine ⟨?_,by rw [num,spec.2,List.reverse_reverse]⟩
  have nonempty : word p k z ≠ [] := by intro eq; simp [eq,lead] at pos
  have hlen : (word p k z).length ≠ 0 := fun he => nonempty (List.length_eq_zero_iff.mp he)
  exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hlen) spec.1

theorem more (p : Row) (k t : Nat) (z : W) :
    ∃ m, word p (k+t) z = word p k m := by
  induction t generalizing z with
  | zero => exact ⟨z,rfl⟩
  | succ t ih =>
    obtain ⟨m,eq⟩ := ih (surround p z)
    exact ⟨m,by rw [← eq]; simp [word,high,low,surround]⟩

theorem agreement (leg : p.good) (k t : Nat) (x y : W) :
    Agree k (num p (k+t) x) (num p k y) := by
  obtain ⟨z,eq⟩ := more p k t x
  have l := lengths leg k
  have := Nat.mul_le_mul_right k leg.2.2.2
  refine ⟨high p k,low p k,z,y,?_,by rw [l.1,l.2.1],?_,(actual leg k y).2⟩
  · rw [l.1]; omega
  · rw [(actual leg _ x).2,eq]; rfl

def out (p q : Row) (g r d k : Nat) : Prop :=
  value (high p k) + value (low p k).reverse + 1 = 10^g * value (high q k) + r ∧
  value (low p k) + value (high p k).reverse =
    value (low q k) + 10^(low p k).length*d

instance (p q : Row) (g r d k : Nat) : Decidable (out p q g r d k) := by
  unfold out; infer_instance

def link (p q : Row) (g r d : Nat) : Prop :=
  p.good ∧ q.good ∧ p.h.length = q.h.length ∧ p.u.length = q.u.length ∧
  out p q g r d 0 ∧ out p q g r d 1

instance (p q : Row) (g r d : Nat) : Decidable (link p q g r d) := by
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

theorem extend (e : link p q g r d) (k : Nat) : out p q g r d k := by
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
        ((value (high p j)+value (low p j).reverse)*10^p.u.length +
          (value p.u+value p.v.reverse)+1 =
          10^g*(value (high q j)*10^p.u.length+value q.u)+r) ∧
        ((value p.v+value p.u.reverse)*10^(low p j).length +
          (value (low p j)+value (high p j).reverse) =
          value q.v*10^(low p j).length+value (low q j) +
          10^p.u.length*10^(low p j).length*d) from by
      simp only [out,high,low,List.reverse_append,value_append,List.length_reverse,
        List.length_append,Nat.pow_add,h,hh,← v,← u]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> grind)
    rw [aux] at e1 ⊢
    have re := inside _ _ _ _ _ (Nat.pow_pos (by decide)) _ _ e0.2 e1.2
    exact ⟨advance _ _ _ _ _ _ _ _ _ ih.1 e0.1 e1.1,by have := ih.2; grind⟩

end EndFrames
