import Intersection

/-!
A carry that crosses one tile boundary. An intermediate word may depend
on the preceding pair of bits. Its predecessor and successor use the
ordinary rows. This covers the sixth step of the base-13 construction.
-/
namespace Intersection
open Coded

variable {b : Nat}
local instance (J : Bit → Prop) [DecidablePred J] : Decidable (∀ i, J i) :=
  decidable_of_iff (∀ x y, J (x,y)) ⟨fun h i => h i.1 i.2, fun h x y => h (x,y)⟩

structure CarryRow (b : Nat) where
  ends : Pair b
  tile : Bool → Bit → Pair b
  core : Bool → Word b
  next : Bool → Bit → Bool

def CarryRow.inside (r : CarryRow b) (s : Bool) : Bits → Word b
  | [] => r.core s
  | i::w => (r.tile s i).wrap (r.inside (r.next s i) w)

def CarryRow.word (r : CarryRow b) (w : Bits) := r.ends.wrap (r.inside false w)

def Changes (o t : Coeff) (x y : Pair b) : Prop :=
  o.a = t.a ∧ x.l.length = x.r.length ∧ y.l.length = y.r.length ∧ x.l.length = y.l.length ∧
  value x.l + value x.r.reverse + t.f + o.u * b ^ x.l.length =
    o.f * b ^ x.l.length + o.a * value y.l + t.u ∧
  value x.r + value x.l.reverse + o.v = value y.r + b ^ x.l.length * t.v

def Outer (m : Coeff) (x y : Pair b) : Prop :=
  x.l.length = x.r.length ∧ y.l.length = y.r.length ∧ x.l.length = y.l.length ∧
  0 < lead x.l ∧ x.l ≠ x.r.reverse ∧
  value x.l + value x.r.reverse + m.f = m.a * value y.l + m.u ∧
  value x.r + value x.l.reverse = value y.r + b ^ x.l.length * m.v

def Bridge (x z : Row b) (y : CarryRow b) (p q : Bool → Coeff) : Prop :=
  Outer (p false) x.ends y.ends ∧ Outer (q false) y.ends z.ends ∧
  ∀ s, Fits (p s) x.core (y.core s) ∧ Fits (q s) (y.core s) z.core ∧
    ∀ i, Changes (p s) (p (y.next s i)) (x.tile i) (y.tile s i) ∧
         Changes (q s) (q (y.next s i)) (y.tile s i) (z.tile i)

instance (x z : Row b) (y : CarryRow b) (p q : Bool → Coeff) :
    Decidable (Bridge x z y p q) := by
  unfold Bridge Outer Fits Changes
  infer_instance

private theorem power_wrap (x : Pair b) (y : Word b) (h : x.l.length = x.r.length) :
    b ^ (x.wrap y).length = b ^ x.l.length * (b ^ y.length * b ^ x.l.length) := by
  simp only [Pair.wrap,List.length_append,Nat.pow_add,h]

private theorem insert {x y : Pair b} {v w : Word b} {o t : Coeff}
    (c : Changes o t x y) (f : Fits t v w) : Fits o (x.wrap v) (y.wrap w) := by
  obtain ⟨ha,hx,hy,hl,e,d⟩ := c
  obtain ⟨u,g⟩ := f
  unfold Fits
  rw [sum_wrap _ _ hx,val_wrap _ _ hy,power_wrap _ _ hx,power_wrap _ _ hy,← hl]
  constructor <;> grind

private theorem through {x y : Pair b} {v w : Word b} {m : Coeff} (hb : 1 < b)
    (o : Outer m x y) (f : Fits m v w) :
    add hb (value (x.wrap v)) = value (y.wrap w) ∧
    (Lychrel hb (value (y.wrap w)) → Lychrel hb (value (x.wrap v))) := by
  obtain ⟨hx,hy,hl,leadx,ne,hi,lo⟩ := o
  obtain ⟨u,g⟩ := f
  have pos : 0 < lead (x.wrap v) := lead_append _ _ leadx
  have eq : add hb (value (x.wrap v)) = value (y.wrap w) := by
    rw [add,(correct hb _ pos).2]
    change mirrorSum (x.wrap v) = _
    rw [sum_wrap _ _ hx,val_wrap _ _ hy,← hl]
    grind
  refine ⟨eq,fun safe => ?_⟩
  have npos : 0 < value (x.wrap v) := by
    apply Nat.lt_of_lt_of_le _ (correct hb _ pos).1
    cases e : x.wrap v with
    | nil => simp [e,lead] at pos
    | cons => simp
  refine ⟨npos,?_⟩
  rintro (_|t)
  · rw [iterate,(correct hb _ pos).2,List.reverse_reverse]
    intro h
    rw [Pair.wrap,List.reverse_append,List.reverse_append] at h
    apply ne
    exact List.append_inj_left (by simpa only [List.append_assoc] using h.symm :
      x.l ++ (v ++ x.r) = x.r.reverse ++ (v.reverse ++ x.l.reverse)) (by simp [hx])
  · rw [iterate,eq]
    exact safe.2 t

theorem Bridge.cross (hb : 1 < b) {x z : Row b} {y : CarryRow b} {p q : Bool → Coeff}
    (ok : Bridge x z y p q) (w : Bits) (safe : Lychrel hb (z.num w)) :
    iterate hb (x.num w) 2 = z.num w ∧ Lychrel hb (x.num w) := by
  have all (s : Bool) (xs : Bits) :
      Fits (p s) (x.inside xs) (y.inside s xs) ∧
      Fits (q s) (y.inside s xs) (z.inside xs) := by
    induction xs generalizing s with
    | nil => exact ⟨(ok.2.2 s).1,(ok.2.2 s).2.1⟩
    | cons i xs ih =>
      obtain ⟨h,g⟩ := (ok.2.2 s).2.2 i
      obtain ⟨a,d⟩ := ih (y.next s i)
      exact ⟨insert h a,insert g d⟩
  obtain ⟨f,g⟩ := all false w
  obtain ⟨a,first⟩ := through hb ok.1 f
  obtain ⟨d,last⟩ := through hb ok.2.1 g
  exact ⟨(congrArg (add hb) a).trans d,first (last safe)⟩

#print axioms Intersection.Bridge.cross
end Intersection
