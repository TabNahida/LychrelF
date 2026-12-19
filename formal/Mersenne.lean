import EvenEntrance

/-! Small ancestors of the seven-digit word in arbitrary integer bases.
We keep the outer three sums while tracing a six-digit parent. For
a possible four-digit origin, an alternating digit sum controls the
middle layer independently of its duration.
-/

namespace Mersenne
open Ordinary PowerBases PowerAncestors EvenEntrance
variable {b d n x y z X Y Z t : Nat}

def balanced (b x y z : Nat) : Prop :=
  x+z+b+1 = y ∨ x+z = y ∨ x+z = y+b+1 ∨ x+z = y+2*(b+1)

def necessary (b x y z : Nat) : Prop :=
  balanced b x y z ∧
  ¬ (b < x ∧ x+z = y+b+1 ∧ x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0)

def initial (d x y z : Nat) : Prop :=
  x = 2*d+1 ∧ y = 2*d ∧ z+1 = 2*d

def chain (d x y z : Nat) : Prop :=
  1 ≤ x ∧ (x = d ∨ d%2 = 1 ∧ 2*x+1 ≤ d) ∧
  ((y = 2*d ∧ z+x = 4*d) ∨ (y = 3*d+1 ∧ z+x+1 = 2*d))

def endRows (d x y z : Nat) : Prop :=
  1 ≤ x ∧
   ((d%2 = 1 ∧ 4*x+1 ≤ d ∧ y = d ∧ z+x = 2*d) ∨
    (d%2 = 0 ∧ 2*x ≤ d ∧
     ((y = 2*x ∧ z = 3*x) ∨ (y = 3*x ∧ z = 5*x) ∨
      (4*x+2 ≤ d ∧ y = 2*d+2*x+2 ∧ z = 3*x+1))))

def six (d x y z : Nat) : Prop :=
  initial d x y z ∨
  chain d x y z ∧ (∃ k : Nat, d+1 = (x+1)*2^k) ∨
  endRows d x y z

def top (b x y z : Nat) : Prop :=
  x = b ∧ y+2 = b ∧ z+1 = b
def lower (d x y z : Nat) : Prop :=
  x = d ∧ y = 3*d ∧ z = 2*d
def special (b : Nat) := ∃ m : Nat, b+1 = 2^(m+2)

def fiveOK (b d x y z : Nat) : Prop :=
  necessary b x y z → special b ∧ (top b x y z ∨ lower d x y z)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


/-- At an even-width center the two outputs of the middle pair have
the same outgoing carry. Only the following five cases remain. -/
def sameSix (b x y z X Y Z : Nat) : Prop :=
  (X = 2*x ∧ Y = 2*y ∧ Z = 2*z) ∨
  (X = 2*x ∧ Y = 2*y+1 ∧ Z+2*b = 2*z+1) ∨
  (X = 2*x+1 ∧ Y+1 = b ∧ y+1 = b ∧ Z+2*b = 2*z+1) ∨
  (X = 2*x+1 ∧ Y+2*b = 2*y ∧ Z = 2*z+1) ∨
  (X = 2*x+1 ∧ Y+2*b = 2*y+1 ∧ Z+2*b = 2*z+2)

theorem six_reduce {a c e f g h i j k l m : Nat}
    (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b ∧ h < b)
    (s0 : col b x 0 0 h i) (s1 : col b y 0 i g j) (s2 : col b z 0 j f k)
    (s3 : col b z 0 k e l) (s4 : col b y 0 l c m) (s5 : col b x 0 m a 0) :
    sameSix b x y z (a+h) (c+g) (e+f) := by
  unfold col at *
  have low : i = 0 := by omega
  have middle : k = l := by omega
  have partition : (j = 0 ∧ m = 0) ∨ (j = 0 ∧ m = 1) ∨ (j = 1 ∧ m = 1) := by omega
  rcases partition with p|p|p
  · by_cases k0 : k = 0
    · left; omega
    · right; left; omega
  · right; right; left; omega
  · right; right; right
    by_cases k0 : k = 0
    · left; omega
    · right; omega

theorem six_closed (base : b = 2*d+1) (pos : 0 < x)
    (step : sameSix b x y z X Y Z) (row : six d X Y Z) : six d x y z := by
  unfold sameSix at step
  rcases row with first | ⟨⟨_,hx,shape⟩,k,size⟩ | ⟨_,last⟩
  · unfold initial at first
    refine Or.inr (Or.inl ⟨⟨pos,Or.inl (by omega),by omega⟩,0,by simp; omega⟩)
  · by_cases even : X%2 = 0
    · right; right; refine ⟨pos,?_⟩
      rcases hx with hd|hd
      · right
        exact ⟨by omega,by omega,by omega⟩
      · left; omega
    · right; left
      have eq : X = 2*x+1 := by omega
      refine ⟨⟨pos,Or.inr ⟨by omega,by omega⟩,?_⟩,k+1,?_⟩
      · have odd : d%2 = 1 := by omega
        omega
      · rw [size,eq,Nat.pow_succ,show 2*x+1+1 = 2*(x+1) by omega]; ac_rfl
  · right; right
    rcases last with C|⟨even,le,D|E|F⟩
    · omega
    · exact ⟨pos,Or.inr ⟨even,by omega,by omega⟩⟩
    · exact ⟨pos,Or.inr ⟨even,by omega,Or.inr (Or.inl (by omega))⟩⟩
    · omega

/-- A five-digit input reaching a six-digit row other than the root
has low carry one. Its two nonboundary pairs give five choices. -/
def rising (b x y z X Y Z : Nat) : Prop :=
  x+1 = X+b ∧
  ((y+1 < b ∧ Y+b = x+y+1 ∧
     ((2*z < b ∧ Z = y+2*z) ∨ (b ≤ 2*z ∧ Z+b = y+2*z+1))) ∨
   (y+1 = b ∧ 2*z+1 < b ∧ Y+2*b = x+y+1 ∧ Z = y+2*z+1) ∨
   (b ≤ y ∧ 2*z+1 < b ∧ Y+2*b = x+y+2 ∧ Z+b = y+2*z+1) ∨
   (b ≤ y+1 ∧ b ≤ 2*z+1 ∧ Y+2*b = x+y+2 ∧ Z+2*b = y+2*z+2))

theorem rise_rule {a c e f g h i j k l : Nat}
    (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b ∧ h < b)
    (s0 : col b x 0 0 h i) (s1 : col b y 0 i g j) (s2 : col b z z j f k)
    (s3 : col b y 0 k e l) (s4 : col b x 0 l c a)
    (lead : 0 < a) (small : a+h < b) :
    rising b x y z (a+h) (c+g) (e+f) := by
  unfold col at *
  have low : i = 1 := by omega
  refine ⟨by omega,?_⟩
  by_cases first : y+1 < b
  · left; refine ⟨first,by omega,?_⟩
    by_cases high : 2*z < b
    · left; omega
    · right; omega
  · right
    by_cases high : 2*z+1 < b
    · by_cases neutral : y+1 = b
      · left; omega
      · right; left; omega
    · right; right; omega

theorem rise_unique (base : b = 2*d+1) (hz : z < b)
    (rule : rising b x y z X Y Z)
    (keep : necessary b x y z)
    (row : chain d X Y Z ∨ endRows d X Y Z) :
    chain d X Y Z ∧ X = 1 ∧ top b x y z := by
  unfold rising at rule
  unfold necessary balanced at keep
  rcases row with prev | ⟨_,tail⟩
  · refine ⟨prev,?_⟩
    unfold chain at prev; unfold top
    rcases prev with ⟨_,hd,left|right⟩
    · rcases hd with h|h <;> omega
    · omega
  · rcases tail with C|⟨even,le,D|E|F⟩ <;> omega

theorem six_enter {a c e f g h i j k l : Nat}
    (base : b = 2*d+1) (hz : z < b)
    (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b ∧ h < b)
    (s0 : col b x 0 0 h i) (s1 : col b y 0 i g j) (s2 : col b z z j f k)
    (s3 : col b y 0 k e l) (s4 : col b x 0 l c a)
    (lead : 0 < a) (row : six d (a+h) (c+g) (e+f)) : fiveOK b d x y z := by
  intro keep
  have first : ¬ initial d (a+h) (c+g) (e+f) := by
    intro root
    unfold initial at root
    unfold necessary balanced at keep
    unfold col at *
    omega
  have other : chain d (a+h) (c+g) (e+f) ∨ endRows d (a+h) (c+g) (e+f) := by
    rcases row with r|p|r
    · exact (first r).elim
    · exact Or.inl p.1
    · exact Or.inr r
  have small : a+h < b := by unfold chain endRows at other; omega
  have rule := rise_rule ok s0 s1 s2 s3 s4 lead small
  obtain ⟨valid,one,shape⟩ := rise_unique base hz rule keep other
  rcases row with r|⟨_,p,size⟩|last
  · exact (first r).elim
  · refine ⟨⟨p,?_⟩,Or.inl shape⟩
    rw [one] at size
    rw [Nat.pow_succ,Nat.pow_succ]; omega
  · unfold chain at valid; unfold endRows at last; omega

theorem odd_d (base : b = 2*d+1) (star : special b) : d%2 = 1 := by
  obtain ⟨m,h⟩ := star
  rw [Nat.pow_succ,Nat.pow_succ] at h; omega

def fourOK (d x y : Nat) : Prop :=
  (x = d ∧ y = 2*d) ∨ (x = 2*d ∧ y = 4*d) ∨ (x = 3*d ∧ y = 4*d)

def threeOK (d x z : Nat) : Prop := (x = 2*d ∧ z = d) ∨ (x = 4*d ∧ z = 2*d)

theorem five_closed {a c e f g i j k l : Nat}
    (_hb : 1 < b) (base : b = 2*d+1)
    (pos : 0 < x) (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b)
    (_max : x < 2*b-1 ∧ y < 2*b-1 ∧ z < b)
    (s0 : col b x 0 0 g i) (s1 : col b y 0 i f j) (s2 : col b z z j e k)
    (s3 : col b y 0 k c l) (s4 : col b x 0 l a 0)
    (row : fiveOK b d (a+g) (c+f) e) : fiveOK b d x y z := by
  intro keep
  unfold col at *
  unfold necessary balanced at keep
  have carry : necessary b (a+g) (c+f) e := by
    unfold necessary balanced; omega
  obtain ⟨star,shape⟩ := row carry
  have _odd := odd_d base star
  clear carry
  refine ⟨star,Or.inr ?_⟩
  unfold top lower at shape; unfold lower; omega

theorem five_enter {a c e f g i j k : Nat}
    (_hb : 1 < b) (base : b = 2*d+1)
    (pos : 0 < x) (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b)
    (_max : x < 2*b-1 ∧ y < 2*b-1)
    (s0 : col b x 0 0 g i) (s1 : col b y 0 i f j)
    (s2 : col b y 0 j e k) (s3 : col b x 0 k c a)
    (lead : 0 < a) (row : fiveOK b d (a+g) (c+f) e) :
    special b ∧ fourOK d x y := by
  unfold col at *
  have carry : necessary b (a+g) (c+f) e := by
    unfold necessary balanced; omega
  obtain ⟨star,shape⟩ := row carry
  have _odd := odd_d base star
  clear carry
  refine ⟨star,?_⟩
  unfold top lower at shape; unfold fourOK; omega

inductive cover (b d : Nat) : Nat → Prop
  | startRow : cover b d (read b (start b))
  | sixRow (a c e f g h : Nat) (ok : canonical b [a,c,e,f,g,h])
      (row : six d (a+h) (c+g) (e+f)) : cover b d (read b [a,c,e,f,g,h])
  | fiveRow (a c e f g : Nat) (ok : canonical b [a,c,e,f,g])
      (row : fiveOK b d (a+g) (c+f) e) : cover b d (read b [a,c,e,f,g])
  | fourRow (a c e f : Nat) (ok : canonical b [a,c,e,f])
      (star : special b) (row : fourOK d (a+f) (c+e)) :
      cover b d (read b [a,c,e,f])
  | threeRow (a c e : Nat) (ok : canonical b [a,c,e])
      (star : special b) (row : threeOK d (a+e) c) :
      cover b d (read b [a,c,e])

local macro "next_column " hb:ident " at " h:ident " as " name:ident : tactic =>
  `(tactic| (obtain ⟨_,_,got,rest⟩ := peel $hb (by omega) (by omega) (by omega) (by omega) $h
             clear $h
             have $name := got
             have $h := rest))
local macro "last_column " hb:ident " at " h:ident " as " name:ident : tactic =>
  `(tactic| (next_column $hb at $h as $name
             simp only [low,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at $h:ident
             rw [$h:ident] at $name:ident))

theorem backward_six {a c e f g h : Nat} (hb : 1 < b) (base : b = 2*d+1) (hn : 0 < n)
    (ok : canonical b [a,c,e,f,g,h]) (row : six d (a+h) (c+g) (e+f))
    (hit : n + rev b n = read b [a,c,e,f,g,h]) : cover b d n := by
  obtain ⟨ds,good,rfl,len,sum⟩ := parent hb hn ok hit
  simp only [List.length_cons,List.length_nil] at len
  simp [canonical,allowed] at ok
  rcases len with h6|h5
  · obtain ⟨p,q,r,s,u,v,rfl⟩ := split6 h6
    refine cover.sixRow _ _ _ _ _ _ good ?_
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    next_column hb at sum as t2
    next_column hb at sum as t3
    next_column hb at sum as t4
    last_column hb at sum as t5
    refine six_closed base (by omega) ?_ row
    unfold col at t0 t1 t2
    rw [Nat.add_comm v p] at t0
    rw [Nat.add_comm u q] at t1
    rw [Nat.add_comm s r] at t2
    exact six_reduce (by omega) t0 t1 t2 t3 t4 t5
  · obtain ⟨p,q,r,s,u,rfl⟩ := split5 (by omega : ds.length = 5)
    refine cover.fiveRow _ _ _ _ _ good ?_
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    next_column hb at sum as t2
    next_column hb at sum as t3
    last_column hb at sum as t4
    unfold col at t0 t1
    rw [Nat.add_comm u p] at t0
    rw [Nat.add_comm s q] at t1
    exact six_enter base (by omega) (by omega) t0 t1 t2 t3 t4 (by omega) row

theorem backward_five {a c e f g : Nat} (hb : 1 < b) (base : b = 2*d+1) (hn : 0 < n)
    (ok : canonical b [a,c,e,f,g]) (row : fiveOK b d (a+g) (c+f) e)
    (hit : n + rev b n = read b [a,c,e,f,g]) : cover b d n := by
  obtain ⟨ds,good,rfl,len,sum⟩ := parent hb hn ok hit
  simp only [List.length_cons,List.length_nil] at len
  simp [canonical,allowed] at ok
  rcases len with h5|h4
  · obtain ⟨p,q,r,s,u,rfl⟩ := split5 h5
    refine cover.fiveRow _ _ _ _ _ good ?_
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    next_column hb at sum as t2
    next_column hb at sum as t3
    last_column hb at sum as t4
    unfold col at t0 t1
    rw [Nat.add_comm u p] at t0
    rw [Nat.add_comm s q] at t1
    exact five_closed hb base (by omega) (by omega) (by omega) t0 t1 t2 t3 t4 row
  · obtain ⟨p,q,r,s,rfl⟩ := split4 (by omega : ds.length = 4)
    have valid := good
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    next_column hb at sum as t2
    last_column hb at sum as t3
    unfold col at t0 t1
    rw [Nat.add_comm s p] at t0
    rw [Nat.add_comm r q] at t1
    obtain ⟨star,shape⟩ := five_enter (x:=p+s) (y:=q+r) hb base (by omega) (by omega)
      (by omega) t0 t1 t2 t3 (by omega) row
    exact cover.fourRow _ _ _ _ valid star shape

theorem split3 {ds : List Nat} (len : ds.length = 3) :
    ∃ a c e, ds = [a,c,e] := by
  obtain ⟨a,ds,rfl,h1⟩ := splitS len
  obtain ⟨c,ds,rfl,h2⟩ := splitS h1
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp h2
  exact ⟨a,c,e,rfl⟩

theorem backward_four {a c e f : Nat} (hb : 1 < b) (base : b = 2*d+1) (hn : 0 < n)
    (ok : canonical b [a,c,e,f]) (star : special b) (row : fourOK d (a+f) (c+e))
    (hit : n + rev b n = read b [a,c,e,f]) : cover b d n := by
  obtain ⟨ds,good,rfl,len,sum⟩ := parent hb hn ok hit
  have odd := odd_d base star
  simp only [List.length_cons,List.length_nil] at len
  simp [canonical,allowed] at ok
  rcases len with h4|h3
  · obtain ⟨p,q,r,s,rfl⟩ := split4 h4
    refine cover.fourRow _ _ _ _ good star ?_
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    next_column hb at sum as t2
    last_column hb at sum as t3
    unfold col at *
    unfold fourOK at row ⊢; left; omega
  · obtain ⟨p,q,r,rfl⟩ := split3 (by omega : ds.length = 3)
    refine cover.threeRow _ _ _ good star ?_
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    last_column hb at sum as t2
    unfold col at *
    unfold fourOK at row; right; omega

theorem backward_three {a c e : Nat} (hb : 1 < b) (base : b = 2*d+1) (hn : 0 < n)
    (ok : canonical b [a,c,e]) (star : special b) (row : threeOK d (a+e) c)
    (hit : n + rev b n = read b [a,c,e]) : cover b d n := by
  obtain ⟨ds,good,rfl,len,sum⟩ := parent hb hn ok hit
  have odd := odd_d base star
  simp only [List.length_cons,List.length_nil] at len
  simp [canonical,allowed] at ok
  rcases len with h3|h2
  · obtain ⟨p,q,r,rfl⟩ := split3 h3
    refine cover.threeRow _ _ _ good star ?_
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    next_column hb at sum as t1
    last_column hb at sum as t2
    unfold col at *
    unfold threeOK at row; left; omega
  · obtain ⟨p,ds,rfl,h1⟩ := splitS (show ds.length = 2 by omega)
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp h1
    simp [canonical,allowed] at good
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
    next_column hb at sum as t0
    last_column hb at sum as t1
    unfold col at *
    unfold threeOK at row; omega

theorem covers (hb : 1 < b) (base : b = 2*d+1) (hn : 0 < n)
    (hit : orbit b n t = read b (start b)) : cover b d n := by
  induction t generalizing n with
  | zero => rw [show n = _ from hit]; exact cover.startRow
  | succ t ih =>
    rw [orbit_eq hb,Coded.iterate,Coded.add,← reversal hb,← orbit_eq hb] at hit
    generalize eq : n + rev b n = s at *
    have rows := ih (show 0 < s by omega) hit
    cases rows with
    | startRow =>
      obtain ⟨a,c,e,f,g,h,ok,rfl,s0,s1,s2⟩ := before_start hb hn eq
      exact cover.sixRow _ _ _ _ _ _ ok (Or.inl (by unfold initial; omega))
    | sixRow _ _ _ _ _ _ ok row => exact backward_six hb base hn ok row eq
    | fiveRow _ _ _ _ _ ok row => exact backward_five hb base hn ok row eq
    | fourRow _ _ _ _ ok star row => exact backward_four hb base hn ok star row eq
    | threeRow _ _ _ ok star row => exact backward_three hb base hn ok star row eq

variable {m : Nat}

def short (b d n : Nat) : Prop :=
  (∃ u v w, canonical b [u,v,w] ∧ n = read b [u,v,w] ∧ threeOK d (u+w) v) ∨
  (∃ u v w z, canonical b [u,v,w,z] ∧ n = read b [u,v,w,z] ∧ fourOK d (u+z) (v+w))

theorem short_only (hb : 1 < b) (small : n < b^4) (h : visitsA b n) :
    special b ∧ short b (b/2) n := by
  obtain ⟨pos,t,hit⟩ := h
  by_cases even : b%2 = 0
  · have low := PowerAncestors.lower hb
      ((even_ancestors hb even pos t).mp (hit.trans (start_value b)))
    have cube := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at cube
    unfold seed at low
    omega
  have large {xs : List Nat} (h : canonical b xs) (le : 5 ≤ xs.length) : b^4 ≤ read b xs :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (show 4 ≤ xs.length-1 by omega)) (leading h)
  cases covers hb (show b = 2*(b/2)+1 by omega) pos hit with
  | startRow =>
    have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
    exact (Nat.not_lt_of_le (large valid (by simp [start])) small).elim
  | sixRow _ _ _ _ _ _ ok _ => exact (Nat.not_lt_of_le (large ok (by simp)) small).elim
  | fiveRow _ _ _ _ _ ok _ => exact (Nat.not_lt_of_le (large ok (by simp)) small).elim
  | fourRow u v w z ok star row => exact ⟨star,Or.inr ⟨u,v,w,z,ok,rfl,row⟩⟩
  | threeRow u v w ok star row => exact ⟨star,Or.inl ⟨u,v,w,ok,rfl,row⟩⟩

theorem prep {qs rs : List Nat} (hb : 1 < b)
    (valid : canonical b qs)
    (step : read b qs + read b qs.reverse = read b rs)
    (next : orbit b (read b rs) t = read b (start b)) :
    orbit b (read b qs) (t+1) = read b (start b) := by
  rw [orbit_eq hb,Coded.iterate,Coded.add,← reversal hb,reverse hb valid,step,← orbit_eq hb]
  exact next

local macro "digit_eq" : tactic =>
  `(tactic| (simp [PowerBases.read]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul]
             grind))

/-- Along this six-digit chain the first pair changes from x to 2x+1. -/
theorem chain_hit {u v w p q r : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (ok : canonical b [u,v,w,p,q,r]) (xpos : 0 < x)
    (depth : d+1 = (x+1)*2^m)
    (s0 : u+r = x) (s1 : v+q = 2*d) (s2 : w+p+x = 4*d) :
    orbit b (read b [u,v,w,p,q,r]) (m+2) = read b (start b) := by
  induction m generalizing u v w p q r x with
  | _ =>
    have le : x ≤ d := by
      have aux {i : Nat} (eq : d+1 = (x+1)*2^i) : x+1 ≤ d+1 := by
        rw [eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)
      have := aux depth
      omega
    let next := [x+1,0,2*d-x,2*d-x-1,2*d,x]
    have valid : canonical b next := by simp [next,canonical,allowed]; omega
    have eq : read b [u,v,w,p,q,r] + read b [u,v,w,p,q,r].reverse = read b next := by
      calc
        _ = (u+r)*(b^5+1) + (v+q)*(b^4+b) + (w+p)*(b^3+b^2) := by
          simp [PowerBases.read]; grind
        _ = read b next := by
          unfold next
          rw [s0,s1,show w+p = 4*d-x by omega,base]
          clear s0 s1 s2 depth
          digit_eq
    apply prep hb ok eq
    first
    | (simp at depth
       have row : layer b 1 (read b next) :=
         ⟨_,_,_,_,_,_,valid,rfl,by omega,by omega,by omega⟩
       exact (reaches hb row).trans (start_value b).symm)
    | (rename_i k ih
       refine ih valid (x:=2*x+1) (by omega) ?_ (by omega) (by omega) (by omega)
       rw [depth,Nat.pow_succ,show 2*x+1+1 = (x+1)*2 by omega]; ac_rfl)

theorem top_hit {u v w p q : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w,p,q])
    (s0 : u+q = 2*d+1) (s1 : v+p = 2*d-1) (s2 : w = 2*d) :
    orbit b (read b [u,v,w,p,q]) (m+3) = read b (start b) := by
  let next := [1,0,2*d,2*d-1,2*d,0]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w,p,q] + read b [u,v,w,p,q].reverse = read b next := by
    calc
      _ = (u+q)*(b^4+1) + (v+p)*(b^3+b) + 2*w*b^2 := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,s2,base]
        clear s0 s1 s2 power
        digit_eq
  apply prep hb ok eq
  refine chain_hit hb base valid (x:=1) (by omega) ?_ (by omega) (by omega) (by omega)
  rw [Nat.pow_succ,Nat.pow_succ] at power; omega

theorem lower_hit {u v w p q : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w,p,q])
    (s0 : u+q = d) (s1 : v+p = 3*d) (s2 : w = 2*d) :
    orbit b (read b [u,v,w,p,q]) (m+4) = read b (start b) := by
  let next := [d+1,d,2*d,d-1,d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w,p,q] + read b [u,v,w,p,q].reverse = read b next := by
    calc
      _ = (u+q)*(b^4+1) + (v+p)*(b^3+b) + 2*w*b^2 := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,s2,base]
        clear s0 s1 s2 power
        digit_eq
  apply prep hb ok eq
  exact top_hit hb base power valid (by omega) (by omega) (by omega)

theorem four_mid {u v w p : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w,p])
    (s0 : u+p = 2*d) (s1 : v+w = 4*d) :
    orbit b (read b [u,v,w,p]) (m+4) = read b (start b) := by
  let next := [1,0,2*d,2*d-1,2*d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w,p] + read b [u,v,w,p].reverse = read b next := by
    calc
      _ = (u+p)*(b^3+1) + (v+w)*(b^2+b) := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,base]
        clear s0 s1 power
        digit_eq
  apply prep hb ok eq
  exact top_hit hb base power valid (by omega) (by omega) (by omega)

theorem four_high {u v w p : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w,p])
    (s0 : u+p = 3*d) (s1 : v+w = 4*d) :
    orbit b (read b [u,v,w,p]) (m+5) = read b (start b) := by
  let next := [1,d,2*d,2*d,d-1]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w,p] + read b [u,v,w,p].reverse = read b next := by
    calc
      _ = (u+p)*(b^3+1) + (v+w)*(b^2+b) := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,base]
        clear s0 s1 power
        digit_eq
  apply prep hb ok eq
  exact lower_hit hb base power valid (by omega) (by omega) (by omega)

theorem four_low {u v w p : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w,p])
    (s0 : u+p = d) (s1 : v+w = 2*d) :
    orbit b (read b [u,v,w,p]) (m+5) = read b (start b) := by
  let next := [d,2*d,2*d,d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w,p] + read b [u,v,w,p].reverse = read b next := by
    calc
      _ = (u+p)*(b^3+1) + (v+w)*(b^2+b) := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,base]
        clear s0 s1 power
        digit_eq
  apply prep hb ok eq
  exact four_mid hb base power valid (by omega) (by omega)

theorem three_high {u v w : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w])
    (s0 : u+w = 4*d) (s1 : v = 2*d) :
    orbit b (read b [u,v,w]) (m+5) = read b (start b) := by
  let next := [1,2*d,2*d,2*d-1]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w] + read b [u,v,w].reverse = read b next := by
    calc
      _ = (u+w)*(b^2+1) + 2*v*b := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,base]
        clear s0 s1 power
        digit_eq
  apply prep hb ok eq
  exact four_mid hb base power valid (by omega) (by omega)

theorem three_low {u v w : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (power : b+1 = 2^(m+2)) (ok : canonical b [u,v,w])
    (s0 : u+w = 2*d) (s1 : v = d) :
    orbit b (read b [u,v,w]) (m+6) = read b (start b) := by
  let next := [2*d,2*d,2*d]
  have valid : canonical b next := by simp [next,canonical,allowed]; omega
  have eq : read b [u,v,w] + read b [u,v,w].reverse = read b next := by
    calc
      _ = (u+w)*(b^2+1) + 2*v*b := by
        simp [PowerBases.read]; grind
      _ = read b next := by
        unfold next
        rw [s0,s1,base]
        clear s0 s1 power
        digit_eq
  apply prep hb ok eq
  exact three_high hb base power valid (by omega) (by omega)

theorem split_base (power : b+1 = 2^(m+2)) : b = 2*(b/2)+1 := by
  rw [Nat.pow_succ] at power; omega

theorem short_times (hb : 1 < b) (power : b+1 = 2^(m+2))
    (form : short b (b/2) n) :
    ∃ t, m+4 ≤ t ∧ t ≤ m+6 ∧ orbit b n t = read b (start b) := by
  have base := split_base power
  rcases form with ⟨u,v,w,ok,rfl,h|h⟩|⟨u,v,w,z,ok,rfl,h|h|h⟩
  · exact ⟨_,by omega,by omega,three_low hb base power ok h.1 h.2⟩
  · exact ⟨_,by omega,by omega,three_high hb base power ok h.1 h.2⟩
  · exact ⟨_,by omega,by omega,four_low hb base power ok h.1 h.2⟩
  · exact ⟨_,by omega,by omega,four_mid hb base power ok h.1 h.2⟩
  · exact ⟨_,by omega,by omega,four_high hb base power ok h.1 h.2⟩

theorem short_bounds (hb : 1 < b) (form : short b d n) : 0 < n ∧ n < b^4 := by
  have limits {xs : List Nat} (ok : canonical b xs) (len : xs.length ≤ 4) :
      0 < read b xs ∧ read b xs < b^4 :=
    ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok),
      Nat.lt_of_lt_of_le (bound hb ok.1).1 (Nat.pow_le_pow_right (by omega) len)⟩
  rcases form with ⟨u,v,w,ok,rfl,_⟩ | ⟨u,v,w,z,ok,rfl,_⟩
  · exact limits ok (by simp)
  · exact limits ok (by simp)

/-- A complete classification of the positive ancestors below b^4. -/
theorem short_iff (hb : 1 < b) (n : Nat) :
    (visitsA b n ∧ n < b^4) ↔
    (∃ m : Nat, b+1 = 2^(m+2)) ∧ short b (b/2) n := by
  refine ⟨fun h => short_only hb h.2 h.1,?_⟩
  rintro ⟨⟨m,power⟩,form⟩
  obtain ⟨pos,lim⟩ := short_bounds hb form
  obtain ⟨t,_,_,hit⟩ := short_times hb power form
  exact ⟨⟨pos,t,hit⟩,lim⟩

theorem least (hb : 1 < b) (power : b+1 = 2^(m+2)) :
    let s := read b [1,b/2,b-2]
    0 < s ∧ s < b^3 ∧ orbit b s (m+6) = read b (start b) ∧
    ∀ n, visitsA b n → s ≤ n := by
  have base := split_base power
  have ok : canonical b [1,b/2,b-2] := by simp [canonical,allowed]; omega
  have pos : 0 < read b [1,b/2,b-2] :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok)
  have lim : read b [1,b/2,b-2] < b^3 := (bound hb ok.1).1
  refine ⟨pos,lim,three_low hb base power ok (by omega) rfl,?_⟩
  intro n meet
  by_cases wide : b^3 ≤ n
  · exact Nat.le_trans (Nat.le_of_lt lim) wide
  have big : b^3 ≤ b^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rcases (short_only hb (by omega : n < b^4) meet).2 with
    ⟨u,v,w,valid,rfl,form⟩|⟨u,v,w,z,valid,rfl,_⟩
  · simp [canonical,allowed] at valid
    unfold threeOK at form
    have mid := Nat.mul_le_mul_right b (show b/2 ≤ v by omega)
    by_cases one : u = 1
    · have last : w = b-2 := by omega
      simp [PowerBases.read,one,last]; omega
    · have grow := Nat.mul_le_mul_right (b^2) (show 2 ≤ u by omega)
      have b2 : b ≤ b^2 := by rw [Nat.pow_succ,Nat.pow_one]; exact Nat.le_mul_of_pos_right _ (by omega)
      simp [PowerBases.read]; omega
  · have : b^3 ≤ read b [u,v,w,z] := leading valid
    omega

theorem existence (hb : 1 < b) :
    (∃ n, visitsA b n ∧ n < b^4) ↔ ∃ m : Nat, b+1 = 2^(m+2) := by
  constructor
  · rintro ⟨n,meet,bound⟩
    exact (short_only hb bound meet).1
  · rintro ⟨m,power⟩
    obtain ⟨pos,lim,hit,_⟩ := least hb power
    exact ⟨_,⟨pos,_,hit⟩,Nat.lt_of_lt_of_le lim (Nat.pow_le_pow_right (by omega) (by decide))⟩

/-- The three-digit witnesses all meet a palindrome immediately or
after one addition. The orbit defining visitsA continues past that hit. -/
theorem early (hb : 1 < b) (meet : visitsA b n) (small : n < b^3) :
    n = rev b n ∨ orbit b n 1 = rev b (orbit b n 1) := by
  have big : b^3 ≤ b^4 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨⟨m,power⟩,form⟩ := short_only hb (by omega : n < b^4) meet
  have base := split_base power
  rcases form with ⟨u,v,w,valid,rfl,h|h⟩|⟨u,v,w,z,valid,rfl,_⟩
  · right
    have ok : canonical b [b-1,b-1,b-1] := by simp [canonical,allowed]; omega
    have eq : orbit b (read b [u,v,w]) 1 = read b [b-1,b-1,b-1] := by
      rw [orbit,orbit,reverse hb valid]
      have h0 : u+w = b-1 := by omega
      have h1 : 2*v = b-1 := by omega
      calc
        _ = (u+w)*(b^2+1)+2*v*b := by simp [PowerBases.read]; grind
        _ = _ := by rw [h0,h1]; simp [PowerBases.read]; grind
    rw [eq,reverse hb ok]; rfl
  · left
    rw [reverse hb valid]
    simp [canonical,allowed] at valid
    rw [show u = w by omega]; rfl
  · have : b^3 ≤ read b [u,v,w,z] := leading valid
    omega

def triples (d : Nat) : List (List Nat) :=
  [2*d,2*d,2*d] :: (List.range (2*d)).map (fun i => [i+1,d,2*d-1-i])

def fours (d : Nat) : List (List Nat) :=
  ((List.range d).flatMap fun i =>
    (List.range (2*d+1)).map (fun j => [i+1,j,2*d-j,d-1-i])) ++
  (List.range (2*d)).map (fun i => [i+1,2*d,2*d,2*d-1-i]) ++
  (List.range (d+1)).map (fun i => [d+i,2*d,2*d,2*d-i])

def inputs (b d : Nat) := (triples d ++ fours d).map (read b)

theorem sizes (base : b = 2*d+1) :
    (triples d).length = b ∧ (fours d).length = d*b+3*d+1 ∧
    2*(inputs b d).length+1 = b^2+4*b := by
  have ht : (triples d).length = b := by simp [triples]; omega
  have hf : (fours d).length = d*b+3*d+1 := by
    simp only [fours,List.length_append,List.length_flatMap,List.length_map,List.length_range]
    have flat : ((List.range d).map fun _ => 2*d+1) = List.replicate (List.range d).length (2*d+1) := by
      exact List.map_eq_replicate_iff.mpr (by intros; rfl)
    rw [flat,List.sum_replicate_nat,List.length_range,base]
    omega
  refine ⟨ht,hf,?_⟩
  rw [inputs,List.length_map,List.length_append,ht,hf,base]
  grind

theorem distinct_words (pos : 0 < d) : (triples d ++ fours d).Nodup := by
  have inject {m : Nat} (f : Nat → List Nat) (inj : ∀ i j, f i = f j → i = j) :
      ((List.range m).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun _ _ ne eq => ne (inj _ _ eq)) List.nodup_range
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [triples,List.nodup_cons]
    refine ⟨?_,inject _ (by simp)⟩
    simp; omega
  · rw [fours,List.nodup_append,List.nodup_append]
    refine ⟨⟨?_,inject _ (by simp),?_⟩,inject _ (by simp),?_⟩
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun _ _ => inject _ (by simp),?_⟩
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i k _ _ ne x hx y hy eq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
      simp at eq; omega
    · intro x hx y hy eq
      simp only [List.mem_flatMap,List.mem_map,List.mem_range] at hx hy
      obtain ⟨i,hi,j,hj,rfl⟩ := hx
      obtain ⟨k,hk,rfl⟩ := hy
      simp at eq; omega
    · intro x hx y hy eq
      simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range] at hx hy
      obtain ⟨k,hk,rfl⟩ := hy
      rcases hx with ⟨i,hi,j,hj,rfl⟩ | ⟨i,hi,rfl⟩ <;> simp at eq <;> omega
  · intro x hx y hy eq
    simp only [triples,fours,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hx hy
    rcases hx with rfl | ⟨_,_,rfl⟩ <;>
      rcases hy with (⟨_,_,_,_,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩ <;> simp at eq

theorem words_valid (hb : 1 < b) (base : b = 2*d+1) {ds : List Nat}
    (mem : ds ∈ triples d ++ fours d) : canonical b ds := by
  simp only [triples,fours,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map,
    List.mem_range] at mem
  rcases mem with (rfl | ⟨i,hi,rfl⟩)|((⟨i,hi,j,hj,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩) <;>
    simp [canonical,allowed] <;> omega

theorem unique_inputs (hb : 1 < b) (base : b = 2*d+1) : (inputs b d).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (distinct_words (by omega : 0 < d))
  intro u v hu hv ne eq
  exact ne (same_word hb (words_valid hb base hu) (words_valid hb base hv) eq)

theorem enumerate (hb : 1 < b) (base : b = 2*d+1) :
    n ∈ inputs b d ↔ short b d n := by
  rw [inputs,List.mem_map]
  constructor
  · rintro ⟨xs,mem,rfl⟩
    have ok := words_valid hb base mem
    simp only [triples,fours,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map,
      List.mem_range] at mem
    rcases mem with (rfl | ⟨i,hi,rfl⟩)|((⟨i,hi,j,hj,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
    · exact Or.inl ⟨_,_,_,ok,rfl,Or.inr (by omega)⟩
    · exact Or.inl ⟨_,_,_,ok,rfl,Or.inl (by omega)⟩
    · exact Or.inr ⟨_,_,_,_,ok,rfl,Or.inl (by omega)⟩
    · exact Or.inr ⟨_,_,_,_,ok,rfl,Or.inr (Or.inl (by omega))⟩
    · exact Or.inr ⟨_,_,_,_,ok,rfl,Or.inr (Or.inr (by omega))⟩
  · intro shape
    rcases shape with ⟨u,v,w,ok,rfl,h⟩|⟨u,v,w,z,ok,rfl,h⟩
    · refine ⟨_,List.mem_append.mpr (Or.inl ?_),rfl⟩
      simp only [triples,List.mem_cons,List.mem_map,List.mem_range]
      simp [canonical,allowed] at ok
      rcases h with h|h
      · exact Or.inr ⟨u-1,by omega,by simp; omega⟩
      · left; simp; omega
    · refine ⟨_,List.mem_append.mpr (Or.inr ?_),rfl⟩
      simp only [fours,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
      simp [canonical,allowed] at ok
      rcases h with h|h|h
      · exact Or.inl (Or.inl ⟨u-1,by omega,v,by omega,by simp; omega⟩)
      · exact Or.inl (Or.inr ⟨u-1,by omega,by simp; omega⟩)
      · exact Or.inr ⟨u-d,by omega,by simp; omega⟩

theorem exact_count (hb : 1 < b) (power : b+1 = 2^(m+2)) :
    ∃ ns : List Nat, ns.Nodup ∧ (∀ n, n ∈ ns ↔ visitsA b n ∧ n < b^4) ∧
      2*ns.length+1 = b^2+4*b := by
  have base := split_base power
  refine ⟨inputs b (b/2),unique_inputs hb base,?_,(sizes base).2.2⟩
  intro n
  rw [enumerate hb base,short_iff hb]
  exact ⟨fun h => ⟨⟨m,power⟩,h⟩,And.right⟩

#print axioms Mersenne.covers
#print axioms Mersenne.chain_hit
#print axioms Mersenne.short_times
#print axioms Mersenne.short_iff
#print axioms Mersenne.least
#print axioms Mersenne.existence
#print axioms Mersenne.early
#print axioms Mersenne.sizes
#print axioms Mersenne.exact_count

end Mersenne
