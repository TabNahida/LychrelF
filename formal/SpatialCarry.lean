import SpatialBase

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

theorem lowEqual (h : Period hb x p) (fit : i+p<width hb x)
    (a : lower hb x (i+p)=lower hb x i) :
    low hb (next b x) (i+p)=low hb (next b x) i := by
  have u := Middle.low_column hb x (i+p)
  have v := Middle.low_column hb x i
  rw [h.2 i fit,a,car,h.2 i fit,a] at u
  rw [car] at v
  omega

theorem loose (h : Period hb x p) (fit : i+p<width hb x)
    (a : low hb (next b x) (i+p) ≠ low hb (next b x) i) :
    lower hb x p=1 ∧ Neutral hb x i := by
  rcases carries hb h (Nat.le_of_lt fit) with c|c
  · exact False.elim (a (lowEqual hb h fit c))
  exact ⟨c.1,c.2.2⟩

theorem plus_one (h : Period hb x p) (fit : i+p<width hb x) :
    low hb (next b x) (i+p) ≤ low hb (next b x) i+1 := by
  rcases carries hb h (Nat.le_of_lt fit) with c|⟨_,v,a⟩
  · rw [lowEqual hb h fit c]; omega
  have u := Middle.low_column hb x (i+p)
  have e := Middle.low_column hb x i
  rw [h.2 i fit,v] at u
  rw [Neutral.zero hb a] at e
  have r : low hb (next b x) i < b := Middle.small hb _ _
  have s : low hb (next b x) (i+p)<b := Middle.small hb _ _
  rcases Middle.either hb (n:=x) (j:=i+1) with c|c <;>
    rcases Middle.either hb (n:=x) (j:=i+p+1) with d|d <;>
    rw [c] at e <;> rw [d] at u <;> simp only [Nat.mul_one,Nat.mul_zero] at e u <;> omega

theorem Neutral.flatLow (h : Neutral hb x i) (lt : j<i) :
    low hb (next b x) j = b-1 := by
  have a := Middle.low_column hb x j
  rw [h j lt,Neutral.zero hb (i:=j) (fun k hk => h k (by omega)),
      Neutral.zero hb (i:=j+1) (fun k hk => h k (by omega)),Nat.mul_zero] at a
  omega

theorem Neutral.highCarry (h : Neutral hb x i) (fit : i≤width hb x)
    (le : j≤i) : upper hb x j = upper hb x 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have f := Middle.high_column hb x j (by omega)
    rw [h j (by omega)] at f
    have a := bitH hb x (j+1)
    have c : high hb (next b x) (j+upper hb x 0) < b := Middle.small hb _ _
    have z := ih (by omega)
    rcases Middle.bit hb (n:=x) (j:=j) with g|g <;>
      rw [g] at f <;> simp only [Nat.mul_zero,Nat.mul_one] at f <;> omega

theorem Neutral.flatHigh (h : Neutral hb x i) (fit : i≤width hb x)
    (g : upper hb x 0=0) (lt : j<i) : high hb (next b x) j=b-1 := by
  have a := Middle.high_column hb x j (by omega)
  rw [h j lt,Neutral.highCarry hb h fit (j:=j+1) (by omega),
      Neutral.highCarry hb h fit (j:=j) (by omega),g,Nat.add_zero j,Nat.mul_zero] at a
  omega

theorem Neutral.newHigh (h : Neutral hb x i) (fit : i≤width hb x)
    (g : upper hb x 0=1) (pos : 0<i) : high hb (next b x) i=0 := by
  have a := Middle.high_column hb x (i-1) (by omega)
  rw [Nat.sub_add_cancel pos,h _ (by omega),Neutral.highCarry hb h fit (Nat.le_refl _),
      Neutral.highCarry hb h fit (j:=i-1) (by omega),g,Nat.mul_one,Nat.sub_add_cancel pos] at a
  omega

theorem second_digit (h : Period hb x p) (fit : p<width hb x)
    (carry : lower hb x p=1) (start : pair hb x 0=b-1) :
    low hb (next b x) p=0 := by
  have r := Middle.low_column hb x p
  have u : low hb (next b x) p < b := Middle.small hb _ _
  have d := h.2 0 (by omega)
  rw [Nat.zero_add] at d
  rw [d,start,carry] at r
  rcases Middle.either hb (n:=x) (j:=p+1) with m|m <;>
    rw [m] at r <;> simp only [Nat.mul_one,Nat.mul_zero] at r <;> omega

end Spatial
