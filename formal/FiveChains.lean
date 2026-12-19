import EntranceBound

/-!
Same-width predecessors of a five-digit class on a path to A.
A carry ambiguity that exists on unrestricted inputs is excluded here.
-/
namespace FiveChains
open Ordinary PowerBases PowerAncestors EvenEntrance Mersenne
variable {b d t n x y z X Y Z u v w p q : Nat}

def invariant (b x y z : Nat) :=
  (2*(2*b-y) ≤ x+1 → x%2=0 ∨ z+1=b) ∧
  (3*(2*b-y) ≤ x → z+1 = b ∧
    ((3 ≤ 2*b-y ∧ x%4 = (2*b-y)%4) ∨ x%2 ≠ (2*b-y)%2)) ∧
  (y+1 = b → x%2 = 0 ∨ x ≤ 2)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem up (base : b = 2*d+1) (ok : x < 2*b-1 ∧ y < 2*b-1 ∧ z < b)
    (rule : rising b x y z X Y Z) (row : chain d X Y Z ∨ endRows d X Y Z) :
    invariant b x y z := by
  unfold invariant
  unfold rising at rule
  constructor
  · intro h
    rcases row with ⟨_,hd,A|B⟩|⟨_,C|⟨even,le,D|E|F⟩⟩ <;> omega
  have hyp : (3*(2*b-y) ≤ x → z+1=b ∧ 3 ≤ 2*b-y ∧ x = b+(2*b-y)-3 ∧ d%2=1) ∧
      y+1 ≠ b := by
    rcases row with ⟨_,hd,A|B⟩|⟨_,C|⟨even,le,D|E|F⟩⟩ <;> omega
  obtain ⟨high,ne⟩ := hyp
  refine ⟨?_,by omega⟩
  intro g
  obtain ⟨h,lt,eq,odd⟩ := high g
  exact ⟨h,Or.inl ⟨lt,by omega⟩⟩

theorem growth {a c e f g h i j k l : Nat}
    (base : b = 2*d+1) (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b ∧ h < b)
    (lim : x < 2*b-1 ∧ y < 2*b-1 ∧ z < b)
    (s0 : col b x 0 0 h i) (s1 : col b y 0 i g j) (s2 : col b z z j f k)
    (s3 : col b y 0 k e l) (s4 : col b x 0 l c a)
    (lead : 0 < a) (row : six d (a+h) (c+g) (e+f)) :
    invariant b x y z := by
  rcases row with root|h1|h2
  · unfold initial at root
    unfold col at *
    have : x+1=b ∧ y+1=b ∧ z+1=b := by omega
    unfold invariant
    omega
  · exact up base lim (rise_rule ok s0 s1 s2 s3 s4 lead (by unfold chain at h1; omega)) (Or.inl h1.1)
  · exact up base lim (rise_rule ok s0 s1 s2 s3 s4 lead (by unfold endRows at h2; omega)) (Or.inr h2)

def same (b x y z X Y Z : Nat) :=
  ∃ j k l : Nat, j ≤ 1 ∧ k ≤ 1 ∧ l ≤ 1 ∧
    X = 2*x+l ∧ Y+b*(j+l) = 2*y+k ∧ Z+b*k = 2*z+j ∧
    (j=1 ↔ b ≤ y) ∧ (l=1 ↔ b ≤ y+k)

theorem fixed {a c e f g i j k l : Nat}
    (ok : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b)
    (s0 : col b x 0 0 g i) (s1 : col b y 0 i f j) (s2 : col b z z j e k)
    (s3 : col b y 0 k c l) (s4 : col b x 0 l a 0) :
    same b x y z (a+g) (c+f) e := by
  unfold col at *
  refine ⟨j,k,l,by omega,by omega,by omega,by omega,?_,?_,by omega,by omega⟩
  · rw [Nat.mul_add]
    rcases s1 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases s3 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> omega
  · rcases s2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> omega

theorem stay (base : b = 2*d+1) (lim : x < b ∧ y < 2*b-1 ∧ z < b ∧ Z < b)
    (step : same b x y z X Y Z) (after : invariant b X Y Z) : invariant b x y z := by
  obtain ⟨j,k,l,hj,hk,hl,hx,hy,hz,jb,lb⟩ := step
  obtain ⟨high,after⟩ := after
  unfold invariant
  refine ⟨?_,?_⟩
  · intro h
    have H : j=1 ∧ l=1 := by omega
    rw [H.1,H.2] at hy
    have hZ : Z+1=b := by have := high (by omega); omega
    rcases show k=0 ∨ k=1 by omega with h|h <;> rw [h] at hz <;> simp at hz <;> omega
  constructor
  · intro g
    have H : j=1 ∧ l=1 := by omega
    rw [H.1,H.2] at hy
    have zmax := (after.1 (by omega)).1
    have keq : k=1 := by
      by_cases zero : k=0
      · rw [zero,Nat.mul_zero] at hz; omega
      omega
    rw [keq,Nat.mul_one] at hz
    have mod4 := (after.1 (by omega)).2
    exact ⟨by omega,Or.inr (by omega)⟩
  · intro ys
    have jeq : j=0 := by omega
    rw [jeq] at hy
    by_cases one : l=1
    · rw [one] at hy
      have high := after.2 (by omega)
      omega
    have zero : l=0 := by omega
    rw [zero] at hy
    simp at hy
    by_cases large : 3 ≤ x
    · have bad := (after.1 (by omega)).2
      omega
    omega

theorem sum_of {ds : List Nat} (hb : 1 < b) (ok : canonical b [u,v,w,p,q])
    (valid : canonical b ds)
    (eq : read b [u,v,w,p,q]+rev b (read b [u,v,w,p,q]) = read b ds) :
    low b [q,p,w,v,u] + low b [u,v,w,p,q] + 0 = low b ds.reverse := by
  have h : rev b (read b [u,v,w,p,q]) = low b [u,v,w,p,q] := by
    rw [reverse hb ok,← low_reverse hb (xs:=[u,v,w,p,q].reverse)
      (by simp [allowed]; simp [canonical,allowed] at ok; omega),List.reverse_reverse]
  rw [Nat.add_zero,low_reverse hb valid.1,← eq,h]
  change low b [u,v,w,p,q].reverse + _ = _
  rw [low_reverse hb ok.1]

local macro "column " hb:ident " at " h:ident " as " name:ident : tactic =>
  `(tactic| (obtain ⟨_,_,got,rest⟩ := peel $hb (by omega) (by omega) (by omega) (by omega) $h
             clear $h
             have $name := got
             have $h := rest))

local macro "extract5" hb:ident ok:ident valid:ident eq:ident
    t0:ident t1:ident t2:ident t3:ident t4:ident : tactic =>
  `(tactic| (have sum := sum_of $hb $ok $valid $eq
             simp [canonical,allowed] at $ok $valid
             simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at sum
             column $hb at sum as $t0
             column $hb at sum as $t1
             column $hb at sum as $t2
             column $hb at sum as $t3
             column $hb at sum as $t4
             simp only [low,Nat.zero_add,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at sum
             rw [sum] at $t4:ident
             unfold col at $t0:ident $t1:ident))

theorem step_six {a c e f g h : Nat} (hb : 1 < b) (base : b = 2*d+1)
    (ok : canonical b [u,v,w,p,q]) (valid : canonical b [a,c,e,f,g,h])
    (eq : read b [u,v,w,p,q]+rev b (read b [u,v,w,p,q]) = read b [a,c,e,f,g,h])
    (row : six d (a+h) (c+g) (e+f)) : invariant b (u+q) (v+p) w := by
  extract5 hb ok valid eq t0 t1 t2 t3 t4
  rw [Nat.add_comm q u] at t0
  rw [Nat.add_comm p v] at t1
  exact growth base (by omega) (by omega) t0 t1 t2 t3 t4 (by omega) row

theorem step_five {a c e f g : Nat} (hb : 1 < b)
    (ok : canonical b [u,v,w,p,q]) (valid : canonical b [a,c,e,f,g])
    (eq : read b [u,v,w,p,q]+rev b (read b [u,v,w,p,q]) = read b [a,c,e,f,g]) :
    same b (u+q) (v+p) w (a+g) (c+f) e ∧ u+q < b := by
  extract5 hb ok valid eq t0 t1 t2 t3 t4
  rw [Nat.add_comm q u] at t0
  rw [Nat.add_comm p v] at t1
  exact ⟨fixed (by omega) t0 t1 t2 t3 t4,by unfold col at t4; omega⟩

theorem all_odd (hb : 1 < b) (base : b = 2*d+1) (ok : canonical b [u,v,w,p,q])
    (hit : orbit b (read b [u,v,w,p,q]) t = read b (start b)) :
    invariant b (u+q) (v+p) w := by
  induction t generalizing u v w p q with
  | zero =>
    have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
    have bad := same_word hb ok valid hit
    simp [start] at bad
  | succ t ih =>
    rw [VanLandingham.shift] at hit
    generalize eq : read b [u,v,w,p,q]+rev b (read b [u,v,w,p,q]) = m at hit
    have low : b^4 ≤ m := Nat.le_trans (leading ok) (by rw [← eq]; exact Nat.le_add_right _ _)
    have pos : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low
    cases covers hb base pos hit with
    | startRow =>
      have hn : 0 < read b [u,v,w,p,q] :=
        Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok)
      obtain ⟨a,c,e,f,g,h,valid,step,_⟩ := before_start hb hn eq
      have bad := same_word hb ok valid step
      simp at bad
    | sixRow a c e f g h valid row => exact step_six hb base ok valid eq row
    | fiveRow a c e f g valid _ =>
      have next := ih valid hit
      obtain ⟨step,le⟩ := step_five hb ok valid eq
      simp [canonical,allowed] at ok valid
      exact stay base (by omega) step next
    | fourRow a c e f valid _ _ => exact False.elim (Nat.not_lt_of_le low (bound hb valid.1).1)
    | threeRow a c e valid _ _ =>
      have tiny : read b [a,c,e] < b^3 := (bound hb valid.1).1
      have : b^3 ≤ b^4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega

/-- For arbitrary odd-base classes there can be two solutions. The
exceptional tuple (odd X at least three, Y=b-1) cannot occur here.
For even bases the center parity already settles the choice. -/
theorem unique {x' y' z' : Nat}
    (guard : b%2=1 → Y+1=b → X%2=0 ∨ X ≤ 2)
    (hx : 0 < x) (a : same b x y z X Y Z) (c : same b x' y' z' X Y Z) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨j,k,l,hj,hk,hl,ax,ay,az,jb,lb⟩ := a
  obtain ⟨J,K,L,hJ,hK,hL,cx,cy,cz,Jb,Lb⟩ := c
  have leq : L=l := by omega
  subst L
  rw [Nat.mul_add] at ay cy
  have eq : j=J := by
    have even (r : Nat) (hr : r ≤ 1) (h : b%2=0) : b*r%2=0 := by
      rcases show r=0 ∨ r=1 by omega with rfl|rfl <;> simp [h]
    by_cases parity : b%2=0
    · have := even k hk parity
      have := even K hK parity
      omega
    apply Classical.byContradiction
    intro ne
    have ls : l=1 := by omega
    rw [ls,Nat.mul_one] at ay cy
    have special : Y+1=b := by
      rcases show j=0 ∨ J=0 by omega with h|h
      · rw [h,Nat.mul_zero] at ay
        omega
      · rw [h,Nat.mul_zero] at cy
        omega
    have := guard (by omega) special
    omega
  subst J
  have : K=k := by omega
  subst K
  omega

theorem no_fork {a c e f g x' y' z' : Nat} (hb : 1 < b)
    (ok : canonical b [a,c,e,f,g]) (meet : visitsA b (read b [a,c,e,f,g]))
    (hx : 0 < x) (left : same b x y z (a+g) (c+f) e) (right : same b x' y' z' (a+g) (c+f) e) :
    x=x' ∧ y=y' ∧ z=z' := by
  apply unique _ hx left right
  intro odd
  obtain ⟨_,t,hit⟩ := meet
  exact (all_odd hb (by omega : b=2*(b/2)+1) ok hit).2.2

/-- Any two five-digit predecessors of any two five-digit members
with equal reflected sums have the same sums and central digit. -/
theorem parent_unique {a c e f g A C E F G U V W P Q : Nat} (hb : 1 < b)
    (left : canonical b [u,v,w,p,q]) (right : canonical b [U,V,W,P,Q])
    (post : canonical b [a,c,e,f,g]) (other : canonical b [A,C,E,F,G])
    (meet : visitsA b (read b [a,c,e,f,g]))
    (eq1 : read b [u,v,w,p,q]+rev b (read b [u,v,w,p,q]) = read b [a,c,e,f,g])
    (eq2 : read b [U,V,W,P,Q]+rev b (read b [U,V,W,P,Q]) = read b [A,C,E,F,G])
    (sums : a+g=A+G ∧ c+f=C+F ∧ e=E) :
    u+q=U+Q ∧ v+p=V+P ∧ w=W := by
  have a1 := (step_five hb left post eq1).1
  have a2 := (step_five hb right other eq2).1
  rw [← sums.1,← sums.2.1,← sums.2.2] at a2
  have hu : 0 < u := left.2
  exact no_fork hb post meet (by omega) a1 a2

#print axioms FiveChains.up
#print axioms FiveChains.stay
#print axioms FiveChains.all_odd
#print axioms FiveChains.no_fork
#print axioms FiveChains.parent_unique

end FiveChains
