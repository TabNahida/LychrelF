import SlowValue

/-! Finite affine returns certify strict Lychrel numbers in every
power-of-two base, even when the first observed return takes many rounds. -/
namespace Slow
open Shift Middle Coded
open RunShell (Slice PairBlock)
set_option maxHeartbeats 3000000
variable {b d x y n h k r : Nat} {hb : 1<b} {u : Slice}

theorem copies (hb : 1<b) (u : Slice) (h : Nat) :
    let v := (tile b 0).copies b u h
    v.val+b^u.len*b^h=b^h*u.val+b^u.len*b^h*b^h := by
  induction h with
  | zero => simp [PairBlock.copies]
  | succ h ih =>
    have z : b-1+1=b := by omega
    dsimp only at ih ⊢
    rw [PairBlock.copies]
    simp only [PairBlock.wrap,RunShell.copies_len,tile,ite_true,Nat.add_zero,
      Nat.mul_one,Nat.pow_add,Nat.mul_two,Nat.pow_succ]
    simp only [tile,ite_true] at ih
    grind

theorem View.formula (hb : 1<b) (v : View b 0 x u) (h : Nat) :
    Match b (width hb x-2) h x (expand b 0 u h).val := by
  have a := copies hb u h
  have e := v.eq
  rw [show width hb x-2=u.len+2 by have := (v.basic hb).1;omega]
  unfold Match
  simp only [expand,PairBlock.wrap,RunShell.copies_len,tile,ite_true,Nat.mul_one,ends,
    show head 0=1 by rfl,show 0-1=0 by rfl,Nat.mul_zero,Nat.add_zero,
    Nat.pow_add,Nat.mul_two,PairBlock.copies] at a e ⊢
  grind

theorem run (hb : 1<b) (pow : 2^r=b) (w : 4≤width hb x) (ph : 0<h)
    (hit : Match b (width hb x-2) h x (atTime b x (2*h*(r+1)))) :
    ∃ u, View b 0 x u ∧ ∀ i,
      Segment hb (2*h*(r+1)) (expand b 0 u i).val (expand b 0 u (i+h)).val := by
  have n : width hb x=width hb x-2+2 := by omega
  have size := hit.size hb n
  have p := positive hb (n:=x) (by omega)
  have t := hit.zeros hb n ph (by omega)
  have q := t.2 (firstZero hb pow p (by omega) size t.1)
  obtain ⟨u,l⟩ := present (start hb pow w (by omega) size t.1 q) w
  have a := l.formula hb h
  have e : (expand b 0 u h).val=atTime b x (2*h*(r+1)) := Nat.add_right_cancel (Eq.trans a (Eq.symm hit))
  have v : View b 0 (atTime b x (2*h*(r+1))) ((tile b 0).copies b u h) :=
    ⟨by omega,RunShell.copies_ok hb (smallTile hb 0) l.sound h,e⟩
  refine ⟨u,l,fun i => ?_⟩
  have c := walk hb pow w size t.1 q l v i
  unfold expand at c ⊢
  rw [RunShell.copies_add] at c
  exact c

theorem progress (hb : 1<b) (v : View b 0 x u)
    (seq : ∀ i, Segment hb n (expand b 0 u i).val (expand b 0 u (i+h)).val)
    (j : Nat) : atTime b x (j*n) = (expand b 0 u (j*h)).val := by
  induction j with
  | zero => simp only [Nat.zero_mul,atTime,Ordinary.orbit,v.eq]
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul,sum,ih]
    exact (seq _).hit

theorem certificate (hb : 1<b) (pow : 2^r=b) (w : 4≤width hb x) (ph : 0<h)
    (hit : Match b (width hb x-2) h x (atTime b x (2*h*(r+1)))) :
    Lychrel hb x ∧
      ∀ j, Match b (width hb x-2) (j*h) x (atTime b x (j*(2*h*(r+1)))) := by
  obtain ⟨u,v,s⟩ := run hb pow w ph hit
  have p := progress hb v s
  constructor
  · refine ⟨positive hb (by omega),?_⟩
    intro t
    let n := 2*h*(r+1)
    have np : 0<n := Nat.mul_pos (Nat.mul_pos (by decide) ph) (by omega)
    have e : t=t/n*n+t%n := by rw [Nat.mul_comm];exact (Nat.div_add_mod t n).symm
    rw [← Ordinary.orbit_eq hb]
    change digits hb (atTime b x t) ≠ (digits hb (atTime b x t)).reverse
    rw [e,sum,p]
    exact (s _).safe _ (Nat.mod_lt _ np)
  · intro j
    rw [p]; exact v.formula hb _

#print axioms certificate
end Slow
