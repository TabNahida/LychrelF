import ScaleFree
import ScaleTwins

/-!
The same outer trace works for every interior of arbitrary width. The
quantifier choosing each pair of 27-digit ends precedes the interior.
-/
namespace ScaleDigits
open Coded
set_option maxHeartbeats 1000000

variable {a b k L t : Nat} {u v x y : Row} {e : Beat} {es : List Beat}

structure Outside (b a : Nat) (e : Beat) (u : Row) : Prop where
  span : u.length=a+a
  valid : legal b u
  hi : positive u
  low : e=.gain → positive u.reverse
  eq : reflect u ↔ e=.land

theorem outside_row (hb : 1<b) (ha : 0<a) (start : Outside b a e u)
    (f : Line b (edge a) u es v) (ht : t≤es.length) :
    ∃ z, Outside b a (tone e es t) z ∧
      ∀ (p : Bool) (x y : Row), legal b x → Line b (tile p) x es y →
        (e=.land → (reflect x ↔ p=true)) →
        ∃ r, r.length=x.length+gains es t ∧
          spell hb (iterate hb (number b (fill a 0 u x)) t) = fill a 0 z r ∧
          (tone e es t=.land → (reflect r ↔ p=true)) := by
  induction t generalizing e u es with
  | zero =>
    exact ⟨u,start,fun _ x _ ok _ initial =>
      ⟨x,rfl,(canonical hb (legal_fill hb start.valid ok a 0)
        ((pos_fill start.span ha _ _).mpr start.hi)).1,initial⟩⟩
  | succ t ih =>
    cases f with
    | nil => simp at ht
    | @cons _ w _ g fs step tail =>
      have front : Outer b a g u w := by simpa [edge,Nat.ne_of_gt ha] using step.turn
      have curr : Outside b a g w := by
        obtain ⟨_,_,j,q,_,m,_,_,lj,lq,pos,last,_⟩ := front
        refine ⟨by rw [m,List.length_append,lj,lq],step.valid,pos,last,?_⟩
        exact ⟨fun s => Classical.byContradiction fun n => step.other ha n s,
          fun land => (step.landing land).mpr rfl⟩
      obtain ⟨z,st,go⟩ := ih curr tail (by simpa using ht)
      rw [shifted]
      refine ⟨z,st,?_⟩
      intro p x y ok line _
      cases line with
      | @cons _ d _ _ _ good cont =>
        have inner : Inner b g x d := good.turn
        obtain ⟨r,len,mid,pal⟩ := go p d y good.valid cont good.landing
        rw [iterate,glued_step hb front inner start.valid ok start.hi ha]
        refine ⟨r,?_,mid,pal⟩
        rw [len,inner.1]
        simp [gains,Nat.add_comm,Nat.add_left_comm]

def seed (b : Nat) (x : Row) := fill 27 0 (outerRow b) (wrap 8 x)

def family (b : Nat) (x : Row) := number b (seed b x)

theorem seed_digits (hb : 31≤b) (hx : legal b x) :
    spell (show 1<b by omega) (family b x) = seed b x := by
  have lo : 1<b := by omega
  exact (canonical lo (legal_fill lo (exterior_valid hb) (wrap_valid lo hx 8) 27 0)
    ((pos_fill (u:=outerRow b) (a:=27) rfl (by decide) _ _).mpr Nat.zero_lt_one)).1

/-- For each step, one choice of high and low ends works for all middle
words, irrespective of their length or contents. -/
theorem free_centers (hl : 5≤L) (ht : t≤8*L+1) :
    ∃ z, Outside (2^L-1) 27 (tone .quiet (plan L) t) z ∧
      ∀ x, legal (2^L-1) x →
        ∃ r : Row, r.length=x.length+16+gains (plan L) t ∧
          spell (base_ok hl) (iterate (base_ok hl) (family (2^L-1) x) t) = fill 27 0 z r := by
  let b := 2^L-1
  have hb : 31≤b := minimum hl
  have start : Outside b 27 .quiet (outerRow b) :=
    ⟨rfl,exterior_valid hb,Nat.zero_lt_one,by simp,by simp [exterior_off]⟩
  obtain ⟨v,f⟩ := Block.rim_ok hl
  obtain ⟨z,st,go⟩ := outside_row (base_ok hl) (by decide) start f (t:=t) (by rwa [plan_len hl])
  refine ⟨z,st,?_⟩
  intro x hx
  have eq : b+1=2^L := by unfold b at *;omega
  obtain ⟨p,v,run⟩ := arbitrary hb eq hl hx
  obtain ⟨r,len,mid,_⟩ := go p (wrap 8 x) v (wrap_valid (base_ok hl) hx _) run (by simp)
  rw [wrap_len] at len
  exact ⟨r,by omega,mid⟩

theorem common_growth (hl : 5≤L) (hx : legal (2^L-1) x) (ht : t≤8*L+1) :
    count (base_ok hl) (family (2^L-1) x) t = 70+x.length+gains (plan L) t ∧
    (palindrome (base_ok hl) (family (2^L-1) x) t → t=2*L) ∧
    (rises L t → positive (spell (base_ok hl)
      (iterate (base_ok hl) (family (2^L-1) x) t)).reverse) := by
  obtain ⟨z,st,all⟩ := free_centers hl ht
  obtain ⟨r,len,word⟩ := all x hx
  refine ⟨?_,?_,?_⟩
  · have w := congrArg List.length word
    rw [fill_len,st.span,len] at w
    simp only [spell,List.length_map,List.length_reverse] at w
    unfold count
    omega
  · rw [palindrome,←spelled,word]
    intro pal
    exact (tone_hit hl _).mp (st.eq.mp (((pal_fill st.span _ _).mp pal).1))
  · rw [word,low_fill st.span (by decide)]
    exact fun h => st.low ((tone_rise hl _).mpr h)

end ScaleDigits
