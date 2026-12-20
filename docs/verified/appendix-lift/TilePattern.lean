import Ordinary

/-! Concatenating disjoint copies of the same integer. The second
multiplier of Tiles reads the occupied positions in reverse order. -/
namespace Ordinary.Tiles
open Coded

variable {b k n : Nat}

theorem zeros (hb : 1 < b) (t : Nat) :
    value (List.replicate t (⟨0,by omega⟩ : Fin b)) = 0 := by
  rw [value,List.reverse_replicate]
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ,fromLow,ih,Nat.mul_zero,Nat.add_zero]

theorem block (hb : 1 < b) {x y g : Nat} (ly : 0 < y)
    (len : width b x ≤ g) :
    width b (x + b^g*y) = g + width b y ∧
    rev b (x + b^g*y) = rev b x * b^(g-width b x+width b y) + rev b y := by
  let u := (digits hb x).reverse
  let v := (digits hb y).reverse
  let p := List.replicate (g-width b x) (⟨0,by omega⟩ : Fin b)
  have a : value u = x := by
    rw [value,show u=(digits hb x).reverse from rfl,List.reverse_reverse]
    exact (EndpointGrowth.standard_form hb x).1
  have c : value v = y := by
    rw [value,show v=(digits hb y).reverse from rfl,List.reverse_reverse]
    exact (EndpointGrowth.standard_form hb y).1
  have hu : u.length = width b x := by simp [u,width_eq hb]
  have hv : v.length = width b y := by simp [v,width_eq hb]
  have hp : p.length = g-width b x := List.length_replicate
  have hz : value p = 0 := zeros hb _
  have hl : 0 < lead (v++(p++u)) := lead_append _ _ ((EndpointGrowth.standard_form hb y).2 ly)
  have e : value (v++(p++u)) = x+b^g*y := by
    rw [value_append,value_append,List.length_append,hp,hu,Nat.sub_add_cancel len,
        hz,Nat.zero_mul,Nat.zero_add,a,c,Nat.mul_comm,Nat.add_comm]
  have hd := (correct hb _ hl).2
  rw [e] at hd
  rw [width_eq hb,reversal hb,hd,List.length_reverse,List.length_append,List.length_append,
      hu,hp,hv,List.reverse_append,List.reverse_append,show p.reverse=p by simp [p]]
  constructor
  · omega
  · rw [List.append_assoc,value_append,value_append,List.length_append,
        List.length_reverse,hv,hp,hz,Nat.zero_mul,Nat.zero_add]
    simp only [u,v,List.reverse_reverse,reversal hb]

/-- k bounds the digit count of the block that is to be copied.
Span a is the largest occupied offset. The outside two positions
are occupied, also when the span is zero. -/
inductive Pattern (b k : Nat) : Nat → Nat → Nat → Prop
  | one : Pattern b k 0 1 1
  | pair {a c f r h s : Nat} (g : Nat)
      (left : Pattern b k a f r) (right : Pattern b k c h s) (gap : k ≤ g) :
      Pattern b k (a+g+c) (f+b^(a+g)*h) (s+b^(c+g)*r)

variable {a c f r h s : Nat}

theorem turn (t : Pattern b k a f r) : Pattern b k a r f := by
  induction t with
  | one => exact .one
  | @pair a c f r h s g l v gap ih jh =>
    rw [show a+g+c=c+g+a by omega]
    exact .pair g jh ih gap

theorem positive (t : Pattern b k a f r) : 0 < f := by
  induction t with
  | one => decide
  | pair => omega

theorem effect (hb : 1 < b) (hn : 0 < n) (hk : width b n ≤ k)
    (t : Pattern b k a f r) :
    width b (f*n) = a + width b n ∧ rev b (f*n) = r * rev b n := by
  induction t with
  | one => simp
  | @pair a c f r h s g l v gap ih jh =>
    have e := block (b:=b) (x:=f*n) (g:=a+g) hb
      (Nat.mul_pos (positive v) hn) (by omega)
    have d : a+g-width b (f*n)+width b (h*n) = c+g := by omega
    rw [d,ih.2,jh.2,jh.1,←Nat.add_assoc] at e
    rw [Nat.add_mul,Nat.mul_assoc (b^(a+g)),Nat.add_mul]
    refine ⟨e.1,?_⟩
    rw [e.2,Nat.mul_comm (r*rev b n),←Nat.mul_assoc,Nat.add_comm]

#print axioms Ordinary.Tiles.block
#print axioms Ordinary.Tiles.turn
#print axioms Ordinary.Tiles.effect
end Ordinary.Tiles
