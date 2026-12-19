import FiveDepth

/-!
The complete ancestry table for the remaining width. A root here is
the last five-digit class, immediately before growth to six digits.
-/
namespace FiveRoots
open Ordinary PowerBases PowerAncestors EvenEntrance FiveCode FiveDepth
variable {b d n t x y z X Y Z a c e f g h i j k l : Nat}

inductive Root (b : Nat) : Nat → Nat → Nat → Nat → Prop where
  | basic {x y z : Nat} (top : x+1=b ∧ y+1=b ∧ z+1=b) : Root b 2 x y z
  | a {d X i x y z : Nat} (base : b = 2*d+1) (pos : 0 < X) (size : d+1 = (X+1)*2^i)
      (outer : x = 2*d+X)
      (shape : (y+X = 2*d ∧ (z=d ∨ z=2*d)) ∨ (y+X = 4*d ∧ z=2*d)) :
      Root b (i+3) x y z
  | d {d X i x y z : Nat} (base : b = 2*d+1) (pos : 0 < X) (size : d = X*2^(i+1))
      (outer : x = 2*d+X) (inner : y=X ∨ y=2*d+X) (center : z=X ∨ z=d+X) :
      Root b (i+4) x y z
  | e {d X i x y z : Nat} (base : b = 2*d+1) (pos : 0 < X) (size : d = X*2^(i+1))
      (outer : x = 2*d+X) (inner : y=2*X ∨ y=2*d+2*X) (center : 2*z=3*X ∨ 2*z=2*d+3*X) :
      Root b (i+4) x y z

def Sums (b x y z a c e f g h : Nat) : Prop :=
  a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b ∧ h < b ∧
  ∃ i j k l, col b x 0 0 h i ∧ col b y 0 i g j ∧ col b z z j f k ∧
      col b y 0 k e l ∧ col b x 0 l c a

theorem digits (hb : 1 < b) (input : holds b n x y z) :
    ∃ a c e f g h, Sums b x y z a c e f g h ∧
      n+rev b n = read b [a,c,e,f,g,h] := by
  have lim := (exists_iff hb).mp ⟨_,input⟩
  unfold valid at lim
  obtain ⟨h,i,hi,s⟩ := EndpointGrowth.column (n:=x) hb (by omega)
  obtain ⟨g,j,hj,s1⟩ := EndpointGrowth.column (n:=y+i) hb (by omega)
  obtain ⟨f,k,hk,s2⟩ := EndpointGrowth.column (n:=z+z+j) hb (by omega)
  obtain ⟨e,l,hl,s3⟩ := EndpointGrowth.column (n:=y+k) hb (by omega)
  obtain ⟨c,a,ha,s4⟩ := EndpointGrowth.column (n:=x+l) hb (by omega)
  refine ⟨a,c.val,e.val,f.val,g.val,h.val,⟨by omega,c.isLt,e.isLt,f.isLt,g.isLt,h.isLt,
    i,j,k,l,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [col] using EndpointGrowth.digit_cases hi s
  · simpa [col] using EndpointGrowth.digit_cases hj s1
  · exact EndpointGrowth.digit_cases hk s2
  · simpa [col] using EndpointGrowth.digit_cases hl s3
  · simpa [col] using EndpointGrowth.digit_cases ha s4
  rw [value hb input]
  simp [PowerBases.read]
  grind

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem backward (base : b=2*d+1) (ok : valid b x y z) (s : Sums b x y z a c e f g h)
    (lead : 0 < a) (row : SixDigits.Row d t (a+h) (c+g) (e+f)) : Root b (t+1) x y z := by
  unfold valid at ok
  obtain ⟨ha,hc,he,hf,hg,hh,i,j,k,l,s0,s1,s2,s3,s4⟩ := s
  have ordinary : Mersenne.initial d (a+h) (c+g) (e+f) → Root b 2 x y z := by
    unfold Mersenne.initial col at *
    intro _
    exact Root.basic (by omega)
  match t with
  | 0 => cases row
  | 1 => cases row with
    | root r => exact ordinary r
  | t+2 =>
    have lim := SixDigits.row_limit row
    have grow := Mersenne.rise_rule (by omega : a < b ∧ c < b ∧ e < b ∧ f < b ∧ g < b ∧ h < b)
      s0 s1 s2 s3 s4 lead (by omega)
    unfold Mersenne.rising at grow
    cases row with
    | ab size shape => exact Root.a base (by omega) size (by omega) (by omega)
    | c size shape => have := SixDigits.half size; omega
    | @de i _ _ _ size shape =>
      have := SixDigits.half size
      rcases shape with D|E
      · exact Root.d base (by omega) size (by omega) (by omega) (by omega)
      · exact Root.e base (by omega) size (by omega) (by omega) (by omega)
    | f size shape => have := SixDigits.half size; omega

theorem forward (hb : 1 < b) (s : Sums b x y z a c e f g h)
    (root : Root b t x y z) :
    0 < a ∧ ((t=2 ∧ a+h=b ∧ c+g+1=b ∧ e+f+2=b) ∨
     ∃ d r, b=2*d+1 ∧ t=r+1 ∧ SixDigits.Row d r (a+h) (c+g) (e+f)) := by
  unfold Sums col at s
  cases root with
  | basic top => exact ⟨by omega,Or.inl (by omega)⟩
  | @a d X i _ _ _ base pos size outer shape =>
    have le := Nat.le_mul_of_pos_right (X+1) (Nat.two_pow_pos i)
    have eq : a+h = X := by omega
    rw [eq]
    refine ⟨by omega,Or.inr ⟨d,i+2,base,rfl,SixDigits.Row.ab size (Or.inl ?_)⟩⟩
    omega
  | @d d X i _ _ _ base pos size outer inner center =>
    have := SixDigits.half size
    have eq : a+h = X := by omega
    rw [eq]
    exact ⟨by omega,Or.inr ⟨d,i+3,base,rfl,SixDigits.Row.de size (Or.inl (by omega))⟩⟩
  | @e d X i _ _ _ base pos size outer inner center =>
    have := SixDigits.half size
    have eq : a+h = X := by omega
    rw [eq]
    exact ⟨by omega,Or.inr ⟨d,i+3,base,rfl,SixDigits.Row.de size (Or.inr (by omega))⟩⟩

theorem root_valid (hb : 1 < b) (root : Root b t x y z) : valid b x y z := by
  unfold valid
  cases root with
  | basic top => omega
  | @a d X i _ _ _ base pos size outer shape =>
    have := Nat.le_mul_of_pos_right (X+1) (Nat.two_pow_pos i)
    omega
  | d base pos size outer inner center => have := SixDigits.half size; omega
  | e base pos size outer inner center => have := SixDigits.half size; omega

theorem arrives (hb : 1 < b) (input : holds b n x y z) (root : Root b t x y z) :
    orbit b n t = read b (start b) := by
  obtain ⟨a,c,e,f,g,h,s,eq⟩ := digits hb input
  obtain ⟨pos,r⟩ := forward hb s root
  have ok : canonical b [a,c,e,f,g,h] := by simp [canonical,allowed]; unfold Sums at s; omega
  rcases r with ⟨rfl,top⟩|⟨d,k,base,rfl,row⟩
  · rw [VanLandingham.shift,eq]
    exact (SixDigits.direct hb ok).mpr top
  · rw [VanLandingham.shift,eq]
    exact (SixDigits.odd_rows hb base ok k).mpr row

theorem real (hb : 1 < b) (root : Root b t x y z) :
    ∃ n, holds b n x y z ∧ visitsA b n := by
  obtain ⟨n,h⟩ := (exists_iff hb).mpr (root_valid hb root)
  exact ⟨_,h,Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (limits hb h).1,_,arrives hb h root⟩

def accepted (b t x y z : Nat) :=
  ∃ i r X Y Z, t=i+r ∧ Root b r X Y Z ∧ code b X Y Z = 2^i*code b x y z

theorem classify (hb : 1 < b) (input : holds b n x y z)
    (hit : orbit b n t = read b (start b)) : accepted b t x y z := by
  induction t generalizing n x y z with
  | zero =>
    have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
    have low : b^6 ≤ n := by rw [show n=read b (start b) from hit]; exact leading valid
    have le := Nat.pow_le_pow_right (n:=b) (by omega) (by decide : 5 ≤ 6)
    have := (limits hb input).2
    omega
  | succ t ih =>
    obtain ⟨a,c,e,f,g,h,s,eq⟩ := digits hb input
    rw [VanLandingham.shift,eq] at hit
    have ds : allowed b [c,e,f,g,h] := by simp [allowed]; unfold Sums at s; omega
    by_cases lead : 0 < a
    · have ok : canonical b [a,c,e,f,g,h] := by simp [canonical,allowed]; unfold Sums at s; omega
      refine ⟨0,t+1,x,y,z,by omega,?_,by simp⟩
      by_cases even : b%2=0
      · obtain ⟨rfl,top⟩ := (SixDigits.even_rows hb even ok _).mp hit
        unfold Sums col at s
        exact Root.basic (by omega)
      have base : b = 2*(b/2)+1 := by omega
      exact backward base ((exists_iff hb).mp ⟨_,input⟩) s lead ((SixDigits.odd_rows hb base ok t).mp hit)
    · have remove : read b [a,c,e,f,g,h] = read b [c,e,f,g,h] := by
        rw [show a=0 by omega,PowerBases.read,Nat.zero_mul,Nat.zero_add]
      rw [remove] at eq hit
      have low : b^4 ≤ read b [c,e,f,g,h] := by rw [← eq]; have := (limits hb input).1; omega
      have good : 0 < c := by
        have rest : read b [e,f,g,h] < b^4 := (bound hb (xs:=[e,f,g,h])
          (by simp [allowed]; simp [allowed] at ds; omega)).1
        apply Nat.lt_of_not_le
        intro bad
        rw [show c=0 by omega,PowerBases.read,Nat.zero_mul,Nat.zero_add] at low
        omega
      have post : holds b (read b [c,e,f,g,h]) (c+h) (e+g) f :=
        ⟨c,e,g,h,⟨ds,good⟩,rfl,rfl,rfl⟩
      have meet : visitsA b (read b [c,e,f,g,h]) :=
        ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low,t,hit⟩
      obtain ⟨i,r,X,Y,Z,ht,root,rel⟩ := ih post hit
      have step := (law hb input post meet).mp (by rw [eq]; exact post)
      refine ⟨i+1,r,X,Y,Z,by omega,root,?_⟩
      rw [rel,step,Nat.pow_succ,Nat.mul_assoc]

theorem membership (hb : 1 < b) (input : holds b n x y z) (t : Nat) :
    orbit b n t = read b (start b) ↔ accepted b t x y z := by
  refine ⟨classify hb input,?_⟩
  rintro ⟨i,r,X,Y,Z,rfl,root,rel⟩
  obtain ⟨m,post,meet⟩ := real hb root
  have next := (iterate_iff hb input post meet i).mpr rel
  rw [VanLandingham.append_at hb (rfl : orbit b n i=orbit b n i)]
  exact arrives hb next root

theorem layer_nonempty (hb : 1 < b) (root : Root b t X Y Z) (i : Nat) :
    (∃ n x y z, holds b n x y z ∧ holds b (orbit b n i) X Y Z) ↔
      2^i ≤ X ∧ 2^i ∣ code b X Y Z := by
  obtain ⟨_,post,meet⟩ := real hb root
  exact depth_iff hb post meet i

/-- All last-five codes occupy a single interval of ratio two.
At most one power-of-two multiple of any input can be in it. -/
theorem interval (hb : 1 < b) (root : Root b t x y z) :
    radix b*(b-1) ≤ code b x y z ∧ code b x y z < 2*(radix b*(b-1)) := by
  have good := root_valid hb root
  have low := (FiveCode.split hb good.2.2.1 good.2.2.2).1
  have span : b-1 ≤ x ∧ x+1 ≤ 2*(b-1) := by
    cases root with
    | basic top => omega
    | @a d X i _ _ _ base pos size outer shape =>
      have := Nat.le_mul_of_pos_right (X+1) (Nat.two_pow_pos i)
      omega
    | d base pos size outer inner center => have := SixDigits.half size; omega
    | e base pos size outer inner center => have := SixDigits.half size; omega
  have bot := Nat.mul_le_mul_left (radix b) span.1
  have top := Nat.mul_le_mul_left (radix b) span.2
  rw [Nat.mul_succ,← Nat.mul_assoc,Nat.mul_comm (radix b) 2,Nat.mul_assoc] at top
  unfold code
  omega

theorem unique_scale {r J A C E T : Nat} (hb : 1 < b) (left : Root b t x y z)
    (right : Root b T A C E) (eq : code b x y z=2^i*r) (eq' : code b A C E=2^J*r) :
    i=J ∧ x=A ∧ y=C ∧ z=E := by
  have low := interval hb left
  have high := interval hb right
  have jump (p q : Nat) (lt : p < q) : 2*(2^p*r) ≤ 2^q*r := by
    rw [← Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  have same : i=J := by
    rcases Nat.lt_trichotomy i J with h|h|h
    · have := jump _ _ h; omega
    · exact h
    · have := jump _ _ h; omega
  obtain ⟨_,h,_⟩ := real hb left
  obtain ⟨_,k,_⟩ := real hb right
  have codeEq : code b x y z = code b A C E := by rw [eq,eq',same]
  have sides := recover_input hb h
  rw [codeEq] at sides
  have := recover_input hb k
  omega

/-- A description using only numeral shapes and integer equations. -/
def listed (b n : Nat) : Prop :=
  n = read b (start b) ∨
  ((∃ m, b+1=2^(m+2)) ∧ Mersenne.short b (b/2) n) ∨
  (∃ x y z t, holds b n x y z ∧ accepted b t x y z) ∨
  (∃ a c e f g h, canonical b [a,c,e,f,g,h] ∧ n=read b [a,c,e,f,g,h] ∧
    SixDigits.accepted b (a+h) (c+g) (e+f))

theorem complete (hb : 1 < b) (n : Nat) : visitsA b n ↔ listed b n := by
  constructor
  · intro meet
    by_cases small : n < b^4
    · exact Or.inr (Or.inl ((Mersenne.short_iff hb n).mp ⟨meet,small⟩))
    obtain ⟨pos,t,hit⟩ := meet
    cases t with
    | zero => exact Or.inl hit
    | succ t =>
      have high := SixDigits.below hb pos t hit
      obtain ⟨ds,ok,rfl,_⟩ := word_of hb pos
      have h := Nat.lt_of_le_of_lt (leading ok) high
      have l := Nat.lt_of_le_of_lt (Nat.le_of_not_gt small) (bound hb ok.1).1
      rw [Nat.pow_lt_pow_iff_right hb] at h l
      right; right
      by_cases isFive : ds.length=5
      · obtain ⟨a,c,e,f,g,rfl⟩ := split5 isFive
        have input : holds b (read b [a,c,e,f,g]) (a+g) (c+f) e :=
          ⟨a,c,f,g,ok,rfl,rfl,rfl⟩
        exact Or.inl ⟨_,_,_,_,input,classify hb input hit⟩
      obtain ⟨a,c,e,f,g,h,rfl⟩ := split6 (by omega : ds.length=6)
      exact Or.inr ⟨_,_,_,_,_,_,ok,rfl,(SixDigits.membership hb ok).mp ⟨pos,_,hit⟩⟩
  · rintro (rfl|short|⟨x,y,z,t,input,h⟩|⟨a,c,e,f,g,h,ok,rfl,yes⟩)
    · have ok : canonical b (start b) := by simp [canonical,allowed,start]; omega
      exact ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading ok),0,rfl⟩
    · exact ((Mersenne.short_iff hb n).mpr short).1
    · exact ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (limits hb input).1,t,
        (membership hb input t).mpr h⟩
    · exact (SixDigits.membership hb ok).mpr yes

#print axioms FiveRoots.backward
#print axioms FiveRoots.forward
#print axioms FiveRoots.root_valid
#print axioms FiveRoots.arrives
#print axioms FiveRoots.membership
#print axioms FiveRoots.layer_nonempty
#print axioms FiveRoots.interval
#print axioms FiveRoots.unique_scale
#print axioms FiveRoots.complete

end FiveRoots
