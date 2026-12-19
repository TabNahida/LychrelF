import Mersenne
import EntranceTensor

/-! Exact six-digit reflected sums and arrival depths for the
seven-digit target A in all integer bases. The parity cases apply
to the base, not to the represented integer.
-/

namespace SixDigits
open Ordinary PowerBases PowerAncestors EvenEntrance Mersenne

variable {b d k t n x y z X Y Z u v w p q r : Nat}

/-- For odd b = 2d+1, index the rows by their distance to A.
The first sum is positive for every canonical input. -/
inductive Row (d : Nat) : Nat → Nat → Nat → Nat → Prop where
  | root {x y z : Nat} (shape : initial d x y z) : Row d 1 x y z
  | ab {k x y z : Nat} (size : d+1 = (x+1)*2^k)
      (shape : (y = 2*d ∧ z+x = 4*d) ∨ (y = 3*d+1 ∧ z+x+1 = 2*d)) :
      Row d (k+2) x y z
  | c {k x y z : Nat} (size : d+1 = (2*x+1)*2^(k+1)) (shape : y = d ∧ z+x = 2*d) :
      Row d (k+4) x y z
  | de {k x y z : Nat} (size : d = x*2^(k+1))
      (shape : (y = 2*x ∧ z = 3*x) ∨ (y = 3*x ∧ z = 5*x)) :
      Row d (k+3) x y z
  | f {k x y z : Nat} (size : d = (2*x+1)*2^(k+1))
      (shape : y = 2*d+2*x+2 ∧ z = 3*x+1) :
      Row d (k+4) x y z

theorem half {p i : Nat} (size : p = x*2^(i+1)) : p%2 = 0 ∧ 2*x ≤ p := by
  have le := Nat.le_mul_of_pos_right x (Nat.two_pow_pos i)
  rw [Nat.pow_succ,← Nat.mul_assoc] at size; omega

theorem row_limit (row : Row d (t+2) x y z) : x ≤ d := by
  cases row with
  | ab size _ =>
    have aux {i : Nat} (eq : d+1 = (x+1)*2^i) : x+1 ≤ d+1 := by
      rw [eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)
    have := aux size; omega
  | c size _ => have := half size; omega
  | de size _ => have := half size; omega
  | f size _ => have := half size; omega

set_option maxHeartbeats 1000000

/-- Every possible six-digit inverse step stays in the specified rows. -/
theorem backward (base : b = 2*d+1) (hx : 0 < x) (step : sameSix b x y z X Y Z)
    (row : Row d t X Y Z) : Row d (t+1) x y z := by
  unfold sameSix at step
  cases row with
  | root shape =>
    unfold initial at shape
    exact Row.ab (k:=0) (by simp; omega) (by omega)
  | @ab k _ _ _ size shape =>
    by_cases odd : X%2 = 1
    · have eq : X = 2*x+1 := by omega
      have hd : d%2 = 1 := by
        cases k with
        | zero => simp at size; omega
        | succ k => have := half size; omega
      refine Row.ab (k:=k+1) ?_ (by omega)
      rw [size,eq,Nat.pow_succ,show 2*x+1+1=(x+1)*2 by omega]; ac_rfl
    · have eq : X = 2*x := by omega
      cases k with
      | zero =>
        simp at size
        exact Row.de (k:=0) (by simp; omega) (by omega)
      | succ k =>
        have hd := half size
        exact Row.c (k:=k) (by rw [← eq]; exact size) (by omega)
  | c size shape =>
    have hd := half size
    omega
  | @de k _ _ _ size shape =>
    have hd := half size
    by_cases even : X%2 = 0
    · have eq : X = x*2 := by omega
      refine Row.de (k:=k+1) ?_ (by omega)
      rw [size,eq,Nat.pow_succ 2 (k+1)]; ac_rfl
    · have eq : X = 2*x+1 := by omega
      exact Row.f (k:=k) (by rw [← eq]; exact size) (by omega)
  | f size shape => omega

/-- The parity and magnitude constraints select the forward image. -/
theorem forward (base : b = 2*d+1) (hx : 0 < x)
    (small : Y ≤ 4*d ∧ Z ≤ 4*d)
    (step : sameSix b x y z X Y Z) (row : Row d (t+2) x y z) :
    Row d (t+1) X Y Z := by
  have lim := row_limit row
  unfold sameSix at step
  cases row with
  | ab size shape =>
    have a : X = 2*x+1 ∧ Y = 2*d ∧ Z+X = 4*d := by omega
    cases t with
    | zero =>
      simp at size
      exact Row.root (by unfold initial; omega)
    | succ t =>
      refine Row.ab (k:=t) ?_ (Or.inl (by omega))
      rw [size,show X+1 = (x+1)*2 by omega,Nat.pow_succ]; ac_rfl
  | @c k _ _ _ size shape =>
    have hd := half size
    refine Row.ab (k:=k+1) ?_ (Or.inl (by omega))
    rw [show X=2*x by omega]; exact size
  | @de k _ _ _ size shape =>
    have hd := half size
    cases k with
    | zero =>
      simp at size
      exact Row.ab (k:=0) (by simp; omega) (by omega)
    | succ k =>
      have le : 4*x ≤ d := by
        have h := half (show d = (x*2)*2^(k+1) by rw [size,Nat.pow_succ]; ac_rfl)
        omega
      refine Row.de (k:=k) ?_ (by omega)
      rw [size,show X=x*2 by omega,Nat.pow_succ]; ac_rfl
  | @f k _ _ _ size shape =>
    have hd := half size
    refine Row.de (k:=k) ?_ (Or.inl (by omega))
    rw [show X=2*x+1 by omega]; exact size

theorem below (hb : 1 < b) (hn : 0 < n) (t : Nat)
    (hit : orbit b n (t+1) = read b (start b)) : n < b^6 := by
  induction t generalizing n with
  | zero =>
    change n + rev b n = read b (start b) at hit
    obtain ⟨a,c,e,f,g,h,ok,rfl,_⟩ := before_start hb hn hit
    exact (bound hb ok.1).1
  | succ t ih =>
    rw [orbit_eq hb,Coded.iterate,Coded.add,← reversal hb,← orbit_eq hb] at hit
    have := ih (n:=n + rev b n) (by omega) hit
    omega

theorem no_growth (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r]) (small : u+r+2 ≤ b) :
    read b [u,v,w,p,q,r] + rev b (read b [u,v,w,p,q,r]) < b^6 := by
  have a : read b [v,w,p,q,r] < b^5 := (bound hb (by
    simp [allowed]; simp [canonical,allowed] at ok; omega)).1
  have c : read b [q,p,w,v,u] < b^5 := (bound hb (by
    simp [allowed]; simp [canonical,allowed] at ok; omega)).1
  have lim := Nat.mul_le_mul_right (b^5) small
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm b] at lim
  rw [reverse hb ok]
  change u*b^5+read b [v,w,p,q,r]+(r*b^5+read b [q,p,w,v,u]) < b^6
  rw [Nat.pow_succ b 5]
  omega

theorem columns {a c e f g h : Nat}
    (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r]) (valid : canonical b [a,c,e,f,g,h])
    (eq : read b [u,v,w,p,q,r] + rev b (read b [u,v,w,p,q,r]) = read b [a,c,e,f,g,h]) :
    sameSix b (u+r) (v+q) (w+p) (a+h) (c+g) (e+f) := by
  have sum : low b [u,v,w,p,q,r].reverse + low b [u,v,w,p,q,r] + 0 =
      low b [a,c,e,f,g,h].reverse := by
    rw [Nat.add_zero,low_reverse hb valid.1,low_reverse hb ok.1]
    have t : rev b (read b [u,v,w,p,q,r]) = low b [u,v,w,p,q,r] := by
      rw [reverse hb ok,← low_reverse hb (xs:=[u,v,w,p,q,r].reverse)
        (by simp [allowed]; simp [canonical,allowed] at ok; omega),List.reverse_reverse]
    rwa [← t]
  simp [canonical,allowed] at ok valid
  simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
  obtain ⟨_,_,t0,h1⟩ := peel hb (by omega) (by omega) (by omega) (by omega) sum
  obtain ⟨_,_,t1,h2⟩ := peel hb (by omega) (by omega) (by omega) (by omega) h1
  obtain ⟨_,_,t2,h3⟩ := peel hb (by omega) (by omega) (by omega) (by omega) h2
  obtain ⟨_,_,t3,h4⟩ := peel hb (by omega) (by omega) (by omega) (by omega) h3
  obtain ⟨_,_,t4,h5⟩ := peel hb (by omega) (by omega) (by omega) (by omega) h4
  obtain ⟨_,_,t5,h6⟩ := peel hb (by omega) (by omega) (by omega) (by omega) h5
  simp only [low,Nat.zero_add] at h6
  rw [h6] at t5
  unfold col at t0 t1 t2
  rw [Nat.add_comm r u] at t0
  rw [Nat.add_comm q v] at t1
  rw [Nat.add_comm p w] at t2
  exact six_reduce (by omega) t0 t1 t2 t3 t4 t5

theorem transition (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r])
    (lim : read b [u,v,w,p,q,r] + rev b (read b [u,v,w,p,q,r]) < b^6) :
    ∃ a c e f g h, canonical b [a,c,e,f,g,h] ∧
     read b [u,v,w,p,q,r] + rev b (read b [u,v,w,p,q,r]) = read b [a,c,e,f,g,h] ∧
     sameSix b (u+r) (v+q) (w+p) (a+h) (c+g) (e+f) := by
  let N := read b [u,v,w,p,q,r] + rev b (read b [u,v,w,p,q,r])
  have low : b^5 ≤ N := Nat.le_trans (leading ok) (Nat.le_add_right _ _)
  have pos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low
  obtain ⟨ds,good,eq,_⟩ := word_of hb pos
  have top : b^(ds.length-1) < b^6 := Nat.lt_of_le_of_lt (leading good) (eq ▸ (show N < b^6 from lim))
  have bot : b^5 < b^ds.length := Nat.lt_of_le_of_lt (eq ▸ low) (bound hb good.1).1
  rw [Nat.pow_lt_pow_iff_right hb] at top bot
  obtain ⟨a,c,e,f,g,h,rfl⟩ := split6 (by omega : ds.length = 6)
  exact ⟨_,_,_,_,_,_,good,eq,columns hb ok good eq⟩

theorem direct (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r]) :
    orbit b (read b [u,v,w,p,q,r]) 1 = read b (start b) ↔
    u+r = b ∧ v+q+1 = b ∧ w+p+2 = b := by
  have pos : 0 < read b [u,v,w,p,q,r] :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok)
  constructor
  · intro hit
    obtain ⟨a,c,e,f,g,h,valid,eq,h0,h1,h2⟩ := before_start hb pos hit
    have same := same_word hb ok valid eq
    simp at same; omega
  · rintro ⟨h0,h1,h2⟩
    rw [orbit,orbit,reverse hb ok]
    exact six_sum h0 h1 h2

theorem later (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p,q,r])
    (t : Nat) :
    orbit b (read b [u,v,w,p,q,r]) (t+1) = read b (start b) ↔
      Row d (t+1) (u+r) (v+q) (w+p) := by
  induction t generalizing u v w p q r with
  | zero =>
    rw [direct hb ok]
    constructor
    · intro hit; exact Row.root (by unfold initial; omega)
    · intro row; cases row with
      | root shape => unfold initial at shape; omega
  | succ t ih =>
    have pos : 0 < read b [u,v,w,p,q,r] :=
      Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok)
    have lead : 0 < u := ok.2
    constructor
    · intro hit
      rw [orbit_eq hb,Coded.iterate,Coded.add,← reversal hb,← orbit_eq hb] at hit
      have lim := below hb (n:=read b [u,v,w,p,q,r]+rev b (read b [u,v,w,p,q,r]))
        (by omega) t hit
      obtain ⟨a,c,e,f,g,h,good,eq,step⟩ := transition hb ok lim
      rw [eq] at hit
      exact backward base (by omega) step ((ih good).mp hit)
    · intro row
      have lim := row_limit row
      obtain ⟨a,c,e,f,g,h,good,eq,step⟩ := transition hb ok (no_growth hb ok (by omega))
      rw [orbit_eq hb,Coded.iterate,Coded.add,← reversal hb,eq,← orbit_eq hb]
      apply (ih good).mpr
      have bound : c+g ≤ 4*d ∧ e+f ≤ 4*d := by
        simp [canonical,allowed] at good; omega
      exact forward base (by omega) bound step row

theorem odd_rows (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p,q,r])
    (t : Nat) :
    orbit b (read b [u,v,w,p,q,r]) t = read b (start b) ↔
      Row d t (u+r) (v+q) (w+p) := by
  cases t with
  | zero =>
    constructor
    · intro h
      have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
      have bad := same_word hb ok valid h
      simp [start] at bad
    · intro row; cases row
  | succ t => exact later hb base ok t

theorem even_rows (hb : 1 < b) (even : b%2 = 0) (ok : canonical b [u,v,w,p,q,r])
    (t : Nat) :
    orbit b (read b [u,v,w,p,q,r]) t = read b (start b) ↔
    t = 1 ∧ u+r = b ∧ v+q+1 = b ∧ w+p+2 = b := by
  have pos : 0 < read b [u,v,w,p,q,r] :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok)
  constructor
  · intro hit
    have row := (even_ancestors hb even pos t).mp (hit.trans (start_value b))
    match t with
    | 0 =>
      have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
      have bad := same_word hb ok valid hit
      simp [start] at bad
    | 1 => exact ⟨rfl,(direct hb ok).mp hit⟩
    | t+2 =>
      obtain ⟨_,_,_,_,_,_,good,eq,_⟩ := row
      have bad := same_word hb ok good eq
      simp [five] at bad
  · rintro ⟨rfl,h⟩
    exact (direct hb ok).mpr h

/-- Incidence on the entire six-digit box. -/
def accepted (b x y z : Nat) : Prop :=
  if b%2 = 0 then x = b ∧ y+1 = b ∧ z+2 = b
  else ∃ t, Row (b/2) t x y z

theorem membership (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r]) :
    visitsA b (read b [u,v,w,p,q,r]) ↔ accepted b (u+r) (v+q) (w+p) := by
  have pos : 0 < read b [u,v,w,p,q,r] :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok)
  unfold visitsA accepted
  rw [and_iff_right pos]
  split
  · next even =>
      simp only [even_rows hb even ok]
      simp
  · next odd =>
      have base : b = 2*(b/2)+1 := by omega
      simp only [odd_rows hb base ok]

/-- Separate the root class from the rows whose first sum is
strictly below half the base. -/
theorem signal (hit : accepted b x y z) :
    (x = b ∧ y+1 = b ∧ z+2 = b) ∨ 2*x < b := by
  unfold accepted at hit
  split at hit
  · exact Or.inl hit
  · next odd =>
      obtain ⟨t,row⟩ := hit
      match t with
      | 0 => cases row
      | 1 => cases row with
        | root shape => unfold initial at shape; left; omega
      | _+2 => have := row_limit row; right; omega

theorem root_signal (hb : 1 < b) : accepted b b (b-1) (b-2) := by
  unfold accepted
  split
  · omega
  · exact ⟨1,Row.root (by unfold initial; omega)⟩

/-- Choosing the two inner sums of the root cuts out a permutation
matrix on the outer pair. -/
theorem paired_minor (hb : 1 < b) (hu : 1 ≤ u ∧ u < b) (hv : 1 ≤ v ∧ v < b) :
    visitsA b (read b [u,0,0,b-2,b-1,b-v]) ↔ u = v := by
  rw [membership hb (by simp [canonical,allowed]; omega),Nat.zero_add,Nat.zero_add]
  constructor
  · intro hit
    unfold accepted at hit
    split at hit
    · omega
    · next odd =>
        obtain ⟨t,row⟩ := hit
        cases row with
        | root shape => unfold initial at shape; omega
        | ab size shape =>
          have le : u+(b-v) ≤ b/2 := by
            have aux {j : Nat} (eq : b/2+1 = (u+(b-v)+1)*2^j) : u+(b-v)+1 ≤ b/2+1 := by
              rw [eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
            have := aux size; omega
          omega
        | c size shape => omega
        | de size shape => have := half size; omega
        | f size shape => omega
  · intro eq
    rw [show u+(b-v) = b by omega]
    exact root_signal hb

def strip (n y : Nat) := (List.range n).map fun i => (i+1,y)

theorem in_strip (hu : 0 < u) (le : u ≤ n) : (u,y) ∈ strip n y :=
  List.mem_map.mpr ⟨u-1,List.mem_range.mpr (by omega),Prod.ext (by simp; omega) rfl⟩

def extras (b n : Nat) : List (Nat × Nat) :=
  if _h : n%2 = 0 ∧ 1 < n then
    strip (n/2) n ++ strip (n/2) (3*(n/2)) ++ extras b (n/2)
  else strip (n/2) (b+n)
termination_by n
decreasing_by omega

theorem extras_bound (b n : Nat) : (extras b n).length ≤ 2*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [extras]
    split
    · have lim := ih (n/2) (by omega)
      simp [strip]; omega
    · simp [strip]; omega

theorem in_de (hu : 0 < u) (le : u ≤ x) (size : n = x*2^(k+1))
    (shape : y = 2*x ∨ y = 3*x) : (u,y) ∈ extras b n := by
  induction k generalizing n with
  | _ =>
    have h := half size
    rw [extras,dite_eq_left (by omega),List.mem_append]
    first
    | (simp at size
       left; rw [List.mem_append]
       rcases shape with eq|eq
       · left; rw [show y = n by omega]; exact in_strip hu (by omega)
       · right; rw [show y = 3*(n/2) by omega]; exact in_strip hu (by omega))
    | (rename_i k ih
       right; apply ih
       rw [Nat.pow_succ,← Nat.mul_assoc] at size; omega)

theorem in_f (hu : 0 < u) (le : u ≤ x) (size : n = (2*x+1)*2^k) :
    (u,b+2*x+1) ∈ extras b n := by
  induction k generalizing n with
  | zero =>
    simp at size
    rw [extras,dite_eq_right (by omega),show b+2*x+1 = b+n by omega]
    exact in_strip hu (by omega)
  | succ k ih =>
    have h := half size
    rw [extras,dite_eq_left (by omega),List.mem_append]
    right; apply ih
    rw [Nat.pow_succ,← Nat.mul_assoc] at size; omega

/-- Candidate nonzero row types for the cut (u,v,q) against (w,p,r).
Each row is determined by u and v+q. -/
def tags (b : Nat) : List (Nat × Nat) :=
  let d := b/2
  strip (b-1) (b-1) ++
  (if b%2 = 0 then [] else
    strip d (3*d+1) ++ (if d%2 = 1 then strip d d else extras b d))

theorem tag_bound (hb : 1 < b) : 2*(tags b).length ≤ 5*(b-1) := by
  have := extras_bound b (b/2)
  simp only [tags,List.length_append]
  split
  · simp [strip]; omega
  · split <;> simp [strip] <;> omega

theorem tagged (hu : 0 < u ∧ u < b) (hit : accepted b (u+r) y z) : (u,y) ∈ tags b := by
  by_cases top : y+1 = b
  · unfold tags
    exact List.mem_append.mpr (Or.inl (by rw [show y = b-1 by omega]; exact in_strip hu.1 (by omega)))
  unfold accepted at hit
  split at hit
  · omega
  · next odd =>
      simp only [tags,ite_eq_right odd,List.mem_append]
      right
      obtain ⟨t,row⟩ := hit
      cases row with
      | root shape => unfold initial at shape; omega
      | ab size shape =>
        have le : u+r ≤ b/2 := by
          have aux {j : Nat} (eq : b/2+1 = (u+r+1)*2^j) : u+r+1 ≤ b/2+1 := by
            rw [eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
          have := aux size; omega
        left; rw [show y = 3*(b/2)+1 by omega]; exact in_strip hu.1 (by omega)
      | c size shape =>
        have h := half size
        right
        rw [ite_eq_left (by omega),shape.1]; exact in_strip hu.1 (by omega)
      | de size shape =>
        have h := half size
        right; rw [ite_eq_right (by omega)]
        exact in_de hu.1 (by omega) size (by omega)
      | f size shape =>
        have h := half size
        right; rw [ite_eq_right (by omega),show y=b+2*(u+r)+1 by omega]
        exact in_f hu.1 (by omega) size

theorem paired_factor (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r]) :
    visitsA b (read b [u,v,w,p,q,r]) ↔
    ∃ a ∈ tags b, a = (u,v+q) ∧ accepted b (a.1+r) a.2 (w+p) := by
  rw [membership hb ok]
  constructor
  · intro h
    exact ⟨_,tagged (by simp [canonical,allowed] at ok; omega) h,rfl,h⟩
  · rintro ⟨a,_,rfl,h⟩
    exact h

abbrev Triple := EntranceTensor.Pair × Nat

def axis (b : Nat) (a : Triple) : Prop :=
  EntranceTensor.axis b a.1 ∧ a.2+1 < b

def indices (b : Nat) : List Triple :=
  (EntranceTensor.enumeration b).flatMap fun pair =>
    (List.range (b-1)).map fun i => (pair,i)

theorem full_axis (b : Nat) :
    (indices b).Nodup ∧ (indices b).length = b*(b-1)^2 ∧
    ∀ a, a ∈ indices b ↔ axis b a := by
  obtain ⟨distinct,size⟩ := EntranceTensor.full_axis b
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro pair _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ ne eq
      exact ne (Prod.mk.inj eq).2
    · apply List.Pairwise.imp_of_mem _ distinct
      intro a c _ _ ne x hx y hy eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact ne (Prod.mk.inj eq).1
  · simp only [indices,List.length_flatMap,List.length_map,List.length_range]
    have flat : ((EntranceTensor.enumeration b).map fun _ => b-1) =
        List.replicate (EntranceTensor.enumeration b).length (b-1) :=
      List.map_eq_replicate_iff.mpr (by intros; rfl)
    rw [flat,List.sum_replicate_nat,size,Nat.pow_two]; ac_rfl
  · rintro ⟨p,i⟩
    simp [indices,axis,EntranceTensor.enumerated]; omega

def entry (b : Nat) (a c : Triple) : Prop :=
  visitsA b (read b [a.1.1,a.1.2,a.2,b-2-c.2,b-1-c.1.2,b-c.1.1])

variable {a c : Triple}

theorem diag (hb : 1 < b) (ha : axis b a) : entry b a a := by
  unfold axis EntranceTensor.axis at ha
  unfold entry
  rw [membership hb (by simp [canonical,allowed]; omega),show a.1.1+(b-a.1.1) = b by omega,
      show a.1.2+(b-1-a.1.2) = b-1 by omega,show a.2+(b-2-a.2) = b-2 by omega]
  exact root_signal hb

/-- Off-diagonal positions of the pivot minor go from the low half
of first digits to the high half. -/
theorem natural_cut (hb : 1 < b) (ha : axis b a) (hc : axis b c)
    (hit : entry b a c) :
    a = c ∨ (2*a.1.1 < b ∧ b < 2*c.1.1) := by
  unfold axis EntranceTensor.axis at ha hc
  unfold entry at hit
  rw [membership hb (by simp [canonical,allowed]; omega)] at hit
  rcases signal hit with root|other
  · exact Or.inl (Prod.ext (Prod.ext (by omega) (by omega)) (by omega))
  · right; omega

/-- Every nonempty subset of the pivot rows has a column with exactly
one selected entry. Apply this to the support of a putative dependence
to obtain full row rank in any characteristic. -/
theorem independent (hb : 1 < b) (use : Triple → Prop)
    (valid : ∀ a, use a → a ∈ indices b) (someRow : ∃ a, use a) :
    ∃ c ∈ indices b, use c ∧ ∀ a, use a → (entry b a c ↔ a = c) := by
  have member (p : Triple) (u : use p) := ((full_axis b).2.2 p).mp (valid p u)
  have pick : ∃ c, use c ∧ (∀ a, use a → 2*a.1.1 < b → 2*c.1.1 < b) := by
    by_cases low : ∃ a, use a ∧ 2*a.1.1 < b
    · obtain ⟨c,hc,less⟩ := low
      exact ⟨c,hc,fun _ _ _ => less⟩
    · obtain ⟨c,hc⟩ := someRow
      exact ⟨c,hc,fun a ha less => False.elim (low ⟨a,ha,less⟩)⟩
  obtain ⟨c,hc,prior⟩ := pick
  refine ⟨c,valid _ hc,hc,?_⟩
  intro a ha
  constructor
  · intro edge
    rcases natural_cut hb (member _ ha) (member _ hc) edge with same|⟨less,more⟩
    · exact same
    · have := prior _ ha less
      omega
  · rintro rfl
    exact diag hb (member _ ha)

#print axioms SixDigits.backward
#print axioms SixDigits.forward
#print axioms SixDigits.odd_rows
#print axioms SixDigits.even_rows
#print axioms SixDigits.membership
#print axioms SixDigits.signal
#print axioms SixDigits.tag_bound
#print axioms SixDigits.paired_factor
#print axioms SixDigits.paired_minor
#print axioms SixDigits.natural_cut
#print axioms SixDigits.full_axis
#print axioms SixDigits.independent

end SixDigits
