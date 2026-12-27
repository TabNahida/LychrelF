import FourLanes

/-!
For b+3=8*2^r, an interval of minimum growth fixes almost all carries
through the third pair. Here r≥3 and the baseline delay is r+3.
-/
namespace FourPair
open EndpointGrowth DyadicGap
set_option maxHeartbeats 1700000
variable {b t A F H D x y z r a j k l i m n h : Nat}

structure Region (b r : Nat) : Prop where
  rank : 3≤r
  exactB : b+3=8*2^r

theorem Region.size (u : Region b r) : 8≤2^r ∧ 61≤b := by
  have h : 8≤2^r := Nat.pow_le_pow_right (by decide : 0<2) u.rank
  have := u.exactB
  omega

/-- A run of ones in the high output and zeros in the low input.
The second alternative describes an unsaturated deficit. -/
theorem Lane.top (w : Lane b x y t A F H D) (high : A+1=2^t) (low : F=0)
    (valid : x+1<2*b) :
    (x+1=b → y+1=b ∧ H+1=2^t ∧ D=0) ∧
    (y+1=b ∨ (D+1=2^t ∧ y+(2*b-x)*2^t=2*b+H)) := by
  induction w with
  | nil => simp; omega
  | @snoc u y t A F H D k l j m prev e ih =>
    have bounds := prev.bounds
    have bits := e.bits
    rw [Nat.pow_succ] at high ⊢
    have old := ih (by omega) (by omega)
    have ka : k=1 := by omega
    have la : l=0 := by omega
    subst k l
    by_cases edge : u+1=b
    · have eq : m=0 := by have := e.1;unfold Gate Out at this;omega
      subst m
      simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at e
      omega
    · have eq : m=1 := by have := e.1;unfold Gate Out at this;omega
      subst m
      simp only [Cell,Gate,Out,Nat.mul_one] at e
      rw [←Nat.mul_assoc]
      omega

theorem Lane.secondCases (w : Lane b x y (r+2) A 0 H D)
    (init : x+1=b) (out : A+3=4*2^r) (hb : 61≤b) :
    D=1 ∧ ((y+3=2*b ∧ H+3=4*2^r) ∨ (y+4=2*b ∧ H+4=4*2^r)) := by
  obtain ⟨v,a,f,h,d,k,l,j,m,w',e,eqs⟩ := w.last
  obtain ⟨u,a',f',h',d',k',l',j',m',w'',e',eqs'⟩ := w'.last
  have := e.bits
  have := e'.bits
  have top := (w''.top (by omega) (by omega) (by omega)).1 init
  have ks : k=1 := by omega
  have ps : k'=0 := by omega
  have ms : m'=0 := by have := e'.1;unfold Gate Out at this;omega
  subst k k' m'
  simp only [Cell,Gate,Out,Nat.mul_zero] at e'
  have fin : m=1 := by have := e.1;unfold Gate Out at this;omega
  subst m
  simp only [Cell,Nat.mul_one] at e
  omega

theorem Lane.third (w : Lane b x y (r+2) A 1 H D)
    (band : Region b r) (out : A+3=4*2^r) (valid : x+1<2*b) :
    x+8≤2*b ∧ (2*b≤y+3 ∨
       (2*b≤x+12 ∧ D+3=4*2^r ∧ y+(2*b-x)*2^r*4=6*b+1+H)) := by
  obtain ⟨v,a,f,h,d,k,l,j,m,w',e,eqs⟩ := w.last
  obtain ⟨u,a',f',h',d',k',l',j',m',w'',e',eqs'⟩ := w'.last
  have hb := band.size
  have total := band.exactB
  have := e.bits
  have := e'.bits
  have top := (w''.top (by omega) (by omega) valid).2
  have ks : k=1 := by omega
  have ps : k'=0 := by omega
  have low : l=1 := by omega
  have low' : l'=0 := by omega
  have ms : m'=0 := by have := e'.1;unfold Gate Out at this;omega
  subst k k' l l' m'
  simp only [Cell,Gate,Out,Nat.mul_zero] at e'
  have fin : m=1 := by have := e.1;unfold Gate Out at this;omega
  subst m
  simp only [Cell,Nat.mul_one] at e
  constructor
  · apply Nat.le_of_not_lt
    intro bad
    have upper := Nat.mul_le_mul_right (2^r) (show 2*b-x≤7 by omega)
    have lower := w''.deficit
    omega
  · rcases top with special|clearance
    · left;omega
    · right
      have highH := w.bounds.2.2.1
      rw [Nat.pow_add] at highH
      have bound : 2*b≤x+12 := by
        apply Nat.le_of_not_lt
        intro bad
        have upper := Nat.mul_le_mul_right (2^r) (show 13≤2*b-x by omega)
        omega
      omega

theorem Lane.early (w : Lane b x y (r+2) A 1 H D)
    (band : Region b r) (out : A+3=4*2^r ∨ A+4=4*2^r) (valid : x+1<2*b) :
    x+8≤2*b ∧ (A+4=4*2^r → 2*b≤x+16) := by
  obtain ⟨v,a,f,h,d,k,l,j,m,w',e,eqs⟩ := w.last
  obtain ⟨u,a',f',h',d',k',l',j',m',w'',e',eqs'⟩ := w'.last
  have hb := band.size
  have total := band.exactB
  have := e.bits
  have := e'.bits
  have top := (w''.top (by omega) (by omega) valid).2
  have ps : k'=0 := by omega
  have low' : l'=0 := by omega
  have ms : m'=0 := by have := e'.1;unfold Gate Out at this;omega
  subst k' l' m'
  simp only [Cell,Gate,Out,Nat.mul_zero] at e'
  constructor
  · apply Nat.le_of_not_lt
    intro bad
    have upper := Nat.mul_le_mul_right (2^r) (show 2*b-x≤7 by omega)
    have lower := w''.deficit
    omega
  · intro small
    have gate := e.1
    unfold Gate Out at gate
    have highH := w''.bounds.2.2.1
    apply Nat.le_of_not_lt
    intro bad
    have upper := Nat.mul_le_mul_right (2^r) (show 17≤2*b-x by omega)
    omega

theorem Lane.force (w : Lane b x y t A F H D) (room : (2*b-x)*2^t≤2*b) :
    A+1=2^t := by
  induction w with
  | nil => rfl
  | @snoc u y t A F H D k l j m prev e ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at room
    have := ih (by omega)
    have low := prev.deficit
    have g := e.1
    unfold Gate Out at g
    rw [Nat.pow_succ]
    omega

theorem Lane.convert (w : Lane b x y t A F H D) (eq : F=0) (same : x+1=b)
    (input : H+1=2^t) : A+1=2^t ∧ y+1=b := by
  induction w with
  | nil => simp [same]
  | @snoc u y t A F H D k l j m prev e ih =>
    have := e.bits
    rw [Nat.pow_succ] at input ⊢
    have bnd := prev.bounds
    have old := ih (by omega) (by omega)
    have p := e.1
    unfold Gate Out at p
    have hk : k=1 := by omega
    have hm : m=0 := by omega
    subst k m
    simp only [Cell,Nat.mul_zero,Nat.mul_one] at e
    omega

theorem Lane.long (second : Lane b x y (r+3) A 0 H D)
    (third : Lane b z a (r+3) H D j k)
    (same : x+1=b) (band : Region b r) (high : 2*b<z+8) : 8*2^r≤A+4 := by
  obtain ⟨_,f1,_,_,_,_,_,_,_,p1,e1,g1⟩ := third.last
  obtain ⟨_,f2,_,_,_,_,_,_,_,p2,e2,g2⟩ := p1.last
  have size := band.size
  have total := band.exactB
  have room := Nat.mul_le_mul_right (2^r) (show 2*b-z≤7 by omega)
  have top := p2.force (by rw [Nat.pow_succ,←Nat.mul_assoc];omega)
  obtain ⟨_,a1,_,_,_,_,_,_,_,l1,b1,q1⟩ := second.last
  obtain ⟨_,a2,_,h2,_,_,_,_,_,l2,b2,q2⟩ := l1.last
  have := b1.bits
  have := b2.bits
  have := e1.bits
  have := e2.bits
  have cap := l2.bounds
  have eq : h2+1=2^(r+1) := by omega
  have ok := (l2.convert (by omega) same eq).1
  rw [Nat.pow_succ] at ok
  omega

variable {X Y Z : Rim}

/-- An increase from (1,b-1) back to (1,b-1), with r+2 quiet steps. -/
structure Link (b r : Nat) (X Y : Rim) : Prop where
  block : Block b X Y (r+2)
  start : X.s=1 ∧ X.q+1=b
  finish : Y.s=1 ∧ Y.q+1=b

/-- The third and fourth sums immediately before the increase are U,V.
I,J are the high outputs and low inputs at pair four. -/
inductive View (b r : Nat) (X Y : Rim) : Prop
  | make (U V I J K M j i m h n : Nat)
      (third : X.u+8≤2*b ∧ (2*b≤U+3 ∨
        (2*b≤X.u+12 ∧ J+3=4*2^r ∧ U+(2*b-X.u)*2^r*4=6*b+1+I)))
      (lane : Lane b X.v V (r+2) I J K M)
      (gate : Gate b U j 1 i m) (last : Gate b V i m h n)
      (one : Y.u+2+b*m=b+j+U)
      (two : Y.v+b*j+b*n=U+i+(V+m))

theorem Link.view (w : Link b r X Y) (band : Region b r) : View b r X Y := by
  obtain ⟨⟨Z,g,e⟩,⟨sx,qx⟩,⟨sy,qy⟩⟩ := w
  have hb := band.size
  have total := band.exactB
  have jump := e.rise
  have zs : Z.s=b := by have := jump.1;unfold Jump at this;omega
  cases g with
  | make A H D I J K M v _ _ s q u d =>
    rw [sx,Nat.one_mul,Nat.pow_add] at s
    have eq : A+3=4*2^r := by omega
    have cf := q.secondCases qx eq hb.2
    have zq : Z.q+3=2*b := by
      have := (jump.2 sy).2 (by omega)
      omega
    have high : H+3=4*2^r := by omega
    obtain ⟨rfl,_⟩ := cf
    have cu := u.third band high (by unfold Valid at v;omega)
    cases e with
    | make k j l i m h n o _ _ _ lo gate third fourth one two =>
      have oo : o=1 := by unfold Out at lo;omega
      have kk : k=1 := by unfold Gate Out at gate;omega
      have ll : l=1 := by unfold Gate Out at gate;omega
      subst k l
      rw [Nat.mul_one] at one
      exact .make _ _ _ _ _ _ _ _ _ _ _ cu d third fourth (by omega) two

theorem Link.lower (w : Link b r X Y) (band : Region b r) : X.u+8≤2*b := by
  cases w.view band with
  | make _ _ _ _ _ _ _ _ _ _ _ t => exact t.1

theorem Link.window (w : Link b r X Y) (band : Region b r) (next : Y.u+8≤2*b) :
    2*b≤X.u+12 := by
  have hb := band.size
  cases w.view band with
  | make U V I J K M j i m h n t _ g _ one =>
    have bits := g.bits
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
      simp only [Gate,Out,Nat.mul_zero,Nat.mul_one] at g one <;> omega

/-- The only third-pair transitions with room on both sides. -/
def Switch (b x y I j m : Nat) : Prop :=
  (x+8=2*b ∧ m=1 ∧ j=1 ∧ y+12=2*b+I) ∨
  (x+10=2*b ∧ m=0 ∧ j=0 ∧ y+16=2*b+I)

theorem Region.pin (band : Region b r) {U I m : Nat}
    (lo : y+8≤2*b) (hi : 2*b≤y+12) (lim : I<4*2^r)
    (third : x+8≤2*b ∧ (2*b≤U+3 ∨
        (2*b≤x+12 ∧ D+3=4*2^r ∧ U+(2*b-x)*2^r*4=6*b+1+I)))
    (gate : Gate b U j 1 i m) (one : y+2+b*m=b+j+U) :
    Switch b x y I j m ∧ D+3=4*2^r := by
  have size := band.size
  have total := band.exactB
  have bits := gate.bits
  unfold Gate Out at gate
  unfold Switch
  rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
  · rw [Nat.mul_zero] at one
    have d : 2*b-x=10 := by
      by_cases u : 2*b-x≤9
      · have := Nat.mul_le_mul_right (2^r) u
        omega
      by_cases l : 11≤2*b-x
      · have := Nat.mul_le_mul_right (2^r) l
        omega
      omega
    rw [d] at third
    omega
  · rw [Nat.mul_one] at one
    have d : 2*b-x=8 := by
      by_cases l : 9≤2*b-x
      · have := Nat.mul_le_mul_right (2^r) l
        omega
      omega
    rw [d] at third
    omega

def TightU (b : Nat) (X : Rim) : Prop := X.u+8=2*b ∨ X.u+10=2*b

theorem Link.tight (w : Link b r X Y) (band : Region b r)
    (lo : Y.u+8≤2*b) (hi : 2*b≤Y.u+12) : TightU b X := by
  cases w.view band with
  | make U V I J K M j i m h n third lane gate _ one =>
    have lim := lane.bounds.1
    rw [Nat.pow_add] at lim
    have := (band.pin lo hi (by omega) third gate one).1
    unfold Switch at this
    unfold TightU
    omega

end FourPair
