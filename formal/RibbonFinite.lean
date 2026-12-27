import RibbonWindow

/-! A quantitative obstruction for a single finite addition. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 5000000

/-- m opposed digit pairs, starting at any common depth in the input.
The carry of a possible leading output digit is outside these slots. -/
def Segment (b : Nat) (X Y : Word) (c d : Nat → Bool) (m : Nat) :=
  ∀ i, i<m →
    Column b (X i) (Y i) (c i) (d i) (c (i+1)) (d (i+1)) ∧
    (c i).toNat ≤ X i+b*(c (i+1)).toNat ∧
    X i+b*(c (i+1)).toNat ≤ 2*(b-1)+(c i).toNat

namespace Window
variable {X Y : Word} {u v b w n m : Nat} {c d : Nat → Bool}

/-- Carry equality swaps sides after each additional column. A difference
in the low carry is possible only where the two digits are equal. -/
theorem swap (hb : 3≤b) {x y : Nat} (hx : x<b) (hy : y<b)
    {a f A F z t Z T : Bool}
    (h : Column b x y a f A F) (k : Column b x y z t Z T) :
    (a=z ↔ F=T) ∧ (f=t ↔ A=Z) ∧ (a≠z → x=y) := by
  have localRule {a f A F : Bool} (h : Column b x y a f A F) :
      (x=y ∧ A=f ∧ F=a) ∨
      (x+1=y ∧ A=f ∧ a=false ∧ F=true) ∨
      (x=y+1 ∧ A=f ∧ a=true ∧ F=false) ∨
      (x=0 ∧ y+1=b ∧ A=true ∧ f=false ∧ a=true ∧ F=false) ∨
      (y=0 ∧ x+1=b ∧ A=false ∧ f=true ∧ a=false ∧ F=true) := by
    cases a <;> cases f <;> cases A <;> cases F <;>
      simp [Column] at h ⊢ <;> omega
  rcases localRule h with ⟨_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_,_,_⟩|⟨_,_,_,_,_,_⟩ <;>
    rcases localRule k with ⟨_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,_,_,_⟩|⟨_,_,_,_,_,_⟩ <;>
    first | omega | grind

theorem offset (hb : 3≤b) (p : Period X w) (q : Period Y w)
    (dx : Digits b X) (dy : Digits b Y) (h : Segment b X Y c d m)
    (i : Nat) (e : i+w<m) :
    (c i=c (i+w) ↔ d (i+1)=d (i+1+w)) ∧ (d i=d (i+w) ↔ c (i+1)=c (i+1+w)) ∧
    (c i≠c (i+w) → X i=Y i) := by
  have a := (h (i+w) e).1
  rw [p i,q i,show i+w+1=i+1+w by omega] at a
  exact swap hb (dx i) (dy i) (h i (by omega)).1 a

theorem lane (hb : 3≤b) (p : Period X w) (q : Period Y w)
    (dx : Digits b X) (dy : Digits b Y) (h : Segment b X Y c d m)
    {r : Nat} (ne : c r≠c (r+w)) (i : Nat) (hi : r+2*i+w<m) :
    X (r+2*i)=Y (r+2*i) := by
  have a := offset hb p q dx dy h
  apply (a _ hi).2.2
  clear a
  induction i with
  | zero => simpa using ne
  | succ i ih =>
    have t := (offset hb p q dx dy h (r+2*i) (by omega)).1
    have s := (offset hb p q dx dy h (r+2*i+1) (by omega)).2.1
    rw [show r+2*(i+1)=r+2*i+1+1 by omega]
    exact (fun eq => ih (by omega) (t.mpr (s.mpr eq)))

theorem wrap {a : Nat → Bool} (hw : 0<w) (e : a 0=a w) (i : Nat) :
    a ((i+1)%w)=a (i%w+1) := by
  rw [←Nat.mod_add_mod]
  have := Nat.mod_lt i hw
  by_cases t : i%w+1=w
  · rw [t,Nat.mod_self,e]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem closeLoop (hw : 0<w) (pw : Period X w) (qw : Period Y w)
    (le : w≤m) (h : Segment b X Y c d m) (a : c 0=c w) (f : d 0=d w) :
    Produced b X Y := by
  refine ⟨fun i => c (i%w),fun i => d (i%w),?_⟩
  intro i
  have hi := h (i%w) (Nat.lt_of_lt_of_le (Nat.mod_lt i hw) le)
  rw [periodic_mod pw, periodic_mod qw,← wrap hw a i,← wrap hw f i] at hi
  exact hi

def threshold (u v : Nat) := u*v+2*(span u+span v-1)

theorem bound (hb : 3≤b) (hu : 0<u) (hv : 0<v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (h : Segment b X Y c d m) (hm : threshold u v ≤ m) : 1<Nat.gcd u v := by
  have p : Period X (u*v) := fun i => congruent px i v
  have q : Period Y (u*v) := by
    rw [Nat.mul_comm];exact fun i => congruent py i u
  unfold threshold at hm
  by_cases a : 1<Nat.gcd u v
  · exact a
  have cop : Nat.Coprime u v := Nat.coprime_iff_gcd_eq_one.mpr
    (by have := Nat.gcd_pos_of_pos_right u hv;omega)
  have au := pos hu
  have av := pos hv
  have same (r : Nat) (e : r≤1) : c r=c (r+u*v) := by
    apply Classical.byContradiction
    intro t
    rcases matching hu hv cop px py (r:=r) (fun i z =>
        lane hb p q dx dy h t i (by omega)) with x|y
    · exact nx x
    exact ny y
  have k : d 0=d (u*v) := by
    have e := (offset hb p q dx dy h 0 (by omega)).2.1.mpr (same 1 (by decide))
    simpa using e
  exact sharedFactor hb hu hv px py dx dy nx ny
    (closeLoop (Nat.mul_pos hu hv) p q (by omega) h (by simpa using same 0 (by decide)) k)

theorem finite (hb : 3≤b) (hu : 2≤u) (hv : 2≤v) (hm : threshold u v≤m) :
    (∃ L H c d, Digits b L ∧ Digits b H ∧ Primitive L u ∧ Primitive H v ∧
      Segment b L H c d m) ↔ 1<Nat.gcd u v := by
  constructor
  · rintro ⟨_,_,_,_,dx,dy,x,y,h⟩
    exact bound hb (by omega) (by omega) x.1 y.1 dx dy (x.varied hu) (y.varied hv) h hm
  intro g
  obtain ⟨L,H,dx,dy,x,y,c,d,h⟩ := (characterize hb hu hv).mpr g
  exact ⟨L,H,c,d,dx,dy,x,y,fun i _ => h i⟩

#print axioms finite
end Window
end Ribbon
