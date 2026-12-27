import ScaleGlue
import ScaleTimes

/-! Run two actual numerals over the same outer tape. The inputs may have
different inner tapes of the same width. -/
namespace ScaleDigits
open Coded
set_option maxHeartbeats 1400000

variable {a b k t l : Nat} {u v x y r s z w m : Row} {e : Beat} {es : List Beat}

structure State (b a : Nat) (e : Beat) (u x y : Row) : Prop where
  span : u.length = a+a
  size : x.length = y.length
  vu : legal b u
  vx : legal b x
  vy : legal b y
  hi : positive u
  low : e = .gain → positive u.reverse
  main : reflect u ↔ e = .land
  left : e = .land → reflect x
  right : e = .land → ¬reflect y

theorem State.step {f : Beat} (h : State b a e u x y) (ha : 0<a)
    (front : Move b (edge a) f u v) (good : Move b (tile true) f x r)
    (bad : Move b (tile false) f y s) :
    State b a f v r s ∧ r.length=x.length+f.up := by
  have outer : Outer b a f u v := by simpa [edge,Nat.ne_of_gt ha] using front.turn
  have ll : Inner b f x r := good.turn
  have rr : Inner b f y s := bad.turn
  obtain ⟨_,_,j,q,_,w,_,_,lj,lq,pos,last,_⟩ := outer
  refine ⟨⟨?_,?_,front.valid,good.valid,bad.valid,pos,last,?_,?_,?_⟩,ll.1⟩
  · rw [w,List.length_append,lj,lq]
  · rw [ll.1,rr.1,h.size]
  · exact ⟨fun a => Classical.byContradiction fun n => front.other ha n a,
      fun land => (front.landing land).mpr rfl⟩
  · exact fun land => (good.landing land).mpr rfl
  · exact fun land pal => Bool.false_ne_true ((bad.landing land).mp pal)

theorem State.start (h : State b a e u x y) (hb : 1<b) (ha : 0<a) (k : Nat) :
    spell hb (number b (fill a k u x)) = fill a k u x ∧
    spell hb (number b (fill a k u y)) = fill a k u y := by
  exact ⟨(canonical hb (legal_fill hb h.vu h.vx a k) ((pos_fill h.span ha k _).mpr h.hi)).1,
    (canonical hb (legal_fill hb h.vu h.vy a k) ((pos_fill h.span ha k _).mpr h.hi)).1⟩

def tone (e : Beat) (es : List Beat) : Nat → Beat
  | 0 => e
  | t+1 => es[t]?.getD .quiet

theorem shifted (e f : Beat) (es : List Beat) (t : Nat) :
    tone e (f :: es) (t+1) = tone f es t := by cases t <;> rfl

theorem along (hb : 1<b) (ha : 0<a) (k : Nat) (h : State b a e u x y)
    (outer : Line b (edge a) u es v) (left : Line b (tile true) x es r)
    (right : Line b (tile false) y es s) (ht : t ≤ es.length) :
    ∃ z p q, State b a (tone e es t) z p q ∧ p.length=x.length+gains es t ∧
      spell hb (iterate hb (number b (fill a k u x)) t) = fill a k z p ∧
      spell hb (iterate hb (number b (fill a k u y)) t) = fill a k z q := by
  induction t generalizing e u x y es with
  | zero => exact ⟨u,x,y,h,rfl,h.start hb ha k⟩
  | succ t ih =>
    cases outer with
    | nil => simp at ht
    | @cons _ w _ f fs step tail =>
      cases left with
      | @cons _ x' _ _ _ good gl =>
        cases right with
        | @cons _ y' _ _ _ bad bl =>
          have front : Outer b a f u w := by simpa [edge,Nat.ne_of_gt ha] using step.turn
          have ll : Inner b f x x' := good.turn
          have rr : Inner b f y y' := bad.turn
          obtain ⟨curr,len⟩ := h.step ha step good bad
          rw [iterate,iterate,glued_step hb front ll h.vu h.vx h.hi ha,
            glued_step hb front rr h.vu h.vy h.hi ha,shifted]
          obtain ⟨z,p,q,c,size,part⟩ := ih curr tail gl bl (by simpa using ht)
          refine ⟨z,p,q,c,?_,part⟩
          rw [size,len]
          simp [gains,Nat.add_comm,Nat.add_left_comm]

end ScaleDigits
