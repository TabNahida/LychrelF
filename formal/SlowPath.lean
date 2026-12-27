import SlowPad

/-! Lifting a finite stretch of actual iterates to arbitrary padding. -/
namespace Slow
open Middle Shift Coded
open RunShell (Slice)
set_option maxHeartbeats 2500000
variable {b d e f n m x y z r k : Nat} {hb : 1<b}

structure Segment (hb : 1<b) (n x y : Nat) : Prop where
  hit : atTime b x n=y
  safe : ∀ i, i<n → digits hb (atTime b x i) ≠ (digits hb (atTime b x i)).reverse

theorem Segment.thenGo (a : Segment hb n x y) (c : Segment hb m y z) :
    Segment hb (n+m) x z := by
  refine ⟨by rw [sum,a.hit,c.hit],?_⟩
  intro i l
  by_cases u : i<n
  · exact a.safe _ u
  rw [show i=n+(i-n) by omega,sum,a.hit]
  exact c.safe _ (by omega)

def Path (hb : 1<b) (n d e x y : Nat) :=
  ∀ ⦃u v⦄, View b d x u → View b e y v → ∀ j,
    Segment hb n (expand b d u j).val (expand b e v j).val

theorem Path.thenGo (a : Path hb n d e x y) (c : Path hb m e f y z)
    (shape : At hb y e) (w : 4≤width hb y) : Path hb (n+m) d f x z := by
  obtain ⟨t,h⟩ := present shape w
  intro u v l r j
  exact (a l h j).thenGo (c h r j)

theorem single {g bit : Nat} (hb : 1<b) (step : next b x=y)
    (len : b^(width hb x)*g=b^(width hb y))
    (link : RunShell.Link b g RunShell.zero (out b bit) (ends b d) (ends b e))
    (inner : RunShell.Link b g (out b bit) (out b bit) (tile b d) (tile b e)) :
    Path hb 1 d e x y := by
  intro u v l r j
  refine ⟨lift hb l r step len link inner j,?_⟩
  intro i h
  rw [show i=0 by omega]
  exact (l.info hb j).2.2.1

theorem View.agree {u v : Slice} (hb : 1<b) (l : View b d x u) (q : View b d x v) : u=v := by
  have w : u.len=v.len := by have := (l.basic hb).1;have := (q.basic hb).1;omega
  have a := RunShell.cancel (p:=ends b d) hb w (l.eq.trans q.eq.symm)
  obtain ⟨i,h,g,k⟩ := l.sound
  obtain ⟨j,h',g',k'⟩ := q.sound
  have eq := Ordinary.same_digits hb (u:=i.reverse) (v:=j.reverse)
    (by simp only [List.length_reverse,h,h',w]) (g.trans (a.trans g'.symm))
  have e := List.reverse_inj.mp eq
  have s := k.symm.trans ((congrArg (fun t => value t.reverse) e).trans k')
  cases u;cases v;simp_all only

theorem idle (hb : 1<b) (d x : Nat) : Path hb 0 d d x x := by
  intro u v l r j
  rw [l.agree hb r]
  exact ⟨rfl,fun _ h => by omega⟩

theorem Round.walk (z : Round hb x r) (pow : 2^r=b) (w : 4≤width hb x)
    : Path hb (r+1) 0 0 x (atTime b x (r+1)) := by
  have fit (i) : 4≤width hb (atTime b x i) := Nat.le_trans w (mono hb x (Nat.zero_le i))
  have tail (i) (le : i≤r) : At hb (atTime b x i) (index i) := z.atStep pow (by omega) le
  have path (i) (le : i≤r) : Path hb i 0 (index i) x (atTime b x i) := by
    induction i with
    | zero => exact idle hb 0 x
    | succ i ih =>
      have l := connect hb pow le
      have e : b^width hb (atTime b x i)*1=b^width hb (atTime b x (i+1)) := by
        rw [Nat.mul_one,show width hb (atTime b x i)=_ from z.held.prefix (by omega),
          show width hb (atTime b x (i+1))=_ from z.held.prefix le]
      exact (ih (by omega)).thenGo (single hb rfl e l.1 l.2) (tail i (by omega)) (fit i)
  have l := finish hb pow
  have e : b^width hb (atTime b x r)*b=b^width hb (atTime b x (r+1)) := by
    rw [z.widths (by omega),show width hb (atTime b x r)=_ from z.held,Nat.pow_succ]
  exact (path r (Nat.le_refl r)).thenGo (single hb rfl e l.1 l.2) (tail r (Nat.le_refl r)) (fit r)

theorem start (hb : 1<b) (pow : 2^r=b) (w : 4≤width hb x) (posK : 0<k)
    (len : width hb (atTime b x (k*(r+1)))=width hb x+k)
    (lo : low hb (atTime b x (k*(r+1))) 0=0)
    (hi : low hb (atTime b x (k*(r+1))) 1=0) : At hb x 0 := by
  have p := positive hb (n:=x) (by omega)
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨e,h,_,_⟩ := split hb pow p len lo
    rw [Nat.succ_mul,sum] at lo hi
    have a : Round hb (atTime b x (k*(r+1))) r := ⟨h,lo,hi⟩
    have s := (a.codes pow (by omega)).1
    cases k with
    | zero => simpa only [Nat.zero_mul,atTime,Ordinary.orbit] using s
    | succ k => exact ih (by omega) e s.2.1 s.2.2.2

theorem walk (hb : 1<b) (pow : 2^r=b) (w : 4≤width hb x)
    (len : width hb (atTime b x (k*(r+1)))=width hb x+k)
    (lo : low hb (atTime b x (k*(r+1))) 0=0)
    (hi : low hb (atTime b x (k*(r+1))) 1=0) :
    Path hb (k*(r+1)) 0 0 x (atTime b x (k*(r+1))) := by
  have p := positive hb (n:=x) (by omega)
  induction k with
  | zero => rw [Nat.zero_mul]; exact idle hb 0 x
  | succ k ih =>
    obtain ⟨e,h,_,_⟩ := split hb pow p len lo
    rw [Nat.succ_mul,sum] at lo hi ⊢
    have a : Round hb (atTime b x (k*(r+1))) r := ⟨h,lo,hi⟩
    have s := (a.codes pow (by omega)).1
    exact (ih e s.2.1 s.2.2.2).thenGo (a.walk pow (by omega)) s (by omega)

#print axioms walk
end Slow
