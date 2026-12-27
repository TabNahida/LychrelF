import FiveMaximum
import VisitLimit

/-! A five-digit shift always encounters a palindrome after the first
addition. Its full intermediate palindrome schedule is read off from
the low binary bits of the radix. -/
namespace SmallShift
open Shift Middle PowerRoots RecoverBase ColumnTape
set_option maxHeartbeats 3400000
variable {b m x r t k a c d e f g H J y z : Nat} {hb : 1<b}

theorem Five.half (v : Five b m k a c d e f g H J y z) : 2*a<m := by
  obtain ⟨n,p,s,eq⟩ := v.parameters
  have bit := v.v
  have low := v.big
  have large := v.two
  have sz := v.size
  have al := v.left
  by_cases q : f=1
  · rw [q,show 2-1=1 by decide,Nat.mul_one] at s
    omega
  have off : f=0 := by omega
  rw [off,Nat.sub_zero] at s
  have lim := (v.shortBit off).1
  by_cases hi : m≤2*a
  · have h := Nat.mul_le_mul_right m (show n≤m by omega)
    have u := Nat.mul_le_mul_right a (show n≤m by omega)
    have v1 := Nat.mul_le_mul_left m hi
    have z := Nat.mul_le_mul_left (m*n) (show k-2≤1 by omega)
    rw [Nat.mul_one] at z
    rw [Nat.mul_comm n m] at h
    rw [Nat.mul_left_comm] at v1
    have pos := Nat.mul_lt_mul_of_pos_left al (show 0<m by omega)
    rw [Nat.mul_assoc 4 m a] at eq
    omega
  omega

theorem sameBits {p q : Nat → Nat}
    (hp : ∀ i, p i≤1) (hq : ∀ i, q i≤1)
    (h : code p r=code q r) (lim : t<r) : p t=q t := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [code,code] at h
    have l := hp r
    have z := hq r
    by_cases a : t=r
    · rw [a];omega
    exact ih (by omega) (by omega)

theorem noBit {p : Nat → Nat} (hp : ∀ i, p i≤1)
    (h : code p r=0) (lim : t<r) : p t=0 :=
  sameBits (p:=p) (q:=fun _ => 0) hp (by intros;omega)
    (h.trans (codeZero (by intros;rfl)).symm) lim

theorem firstBit {p : Nat → Nat} (size : 0<r) (small : 2*code p r<2^r) :
    p 0=0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [code,Nat.pow_succ] at small
    by_cases i : r=0
    · subst r
      simp [code] at small
      omega
    exact ih (by omega) (by omega)

theorem noFlow (s : Schedule hb x r) (lim : t<r)
    (bits : ∀ i, i≤width hb x → up hb x i t=0) :
    Ordinary.rev b (atTime b x (t+1))=atTime b x (t+1) := by
  have lowzero (i : Nat) (hi : i≤width hb x) : down hb x i t=0 := by
    have h := bits (width hb x-i) (by omega)
    rw [up,upper,s.widths _ (by omega),show width hb x-(width hb x-i)=i by omega] at h
    exact h
  have same (j : Nat) (ok : j<width hb (atTime b x (t+1))) :
      high hb (atTime b x (t+1)) j=low hb (atTime b x (t+1)) j := by
    rw [s.widths _ (by omega)] at ok
    have q := col hb (n:=atTime b x t) (j:=j) (by rw [s.widths _ (by omega)];omega)
    simp only [s.earlier t lim,Nat.add_zero] at q
    change Col _ _ (up hb x j t) (down hb x j t) (up hb x (j+1) t) (down hb x (j+1) t)
      (high hb (atTime b x (t+1)) j) (low hb (atTime b x (t+1)) j) at q
    rw [bits _ (by omega),bits _ (by omega),lowzero _ (by omega),lowzero _ (by omega)] at q
    unfold Col at q;omega
  rw [←opposite hb]
  exact (equal (b:=b) (d:=width hb (atTime b x (t+1)))
    (u:=high hb (atTime b x (t+1))) (v:=low hb (atTime b x (t+1))) same).trans
      (represent hb _)

theorem times (s : Schedule hb x r) (size : width hb x=5) (lim : t<r) :
    Ordinary.rev b (atTime b x (t+1))=atTime b x (t+1) ↔ up hb x 1 t=0 := by
  constructor
  · exact fun p => (Visit.zeroCarries s lim p (by omega : 1≤width hb x)).1
  intro zero
  obtain ⟨c,g⟩ := (equations s (by omega) size).quiet
  have l := (lastPair s).2
  rw [size] at l
  apply noFlow s lim
  intro i hi
  have bound (j t : Nat) : up hb x j t≤1 := bit_bound hb _ _
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=width hb x by omega) with h|h|h|h|h|h
  · rw [h];exact s.earlier _ lim
  · rw [h];exact zero
  · rw [h];exact noBit (bound 2) c lim
  · rw [h,←sameBits (bound 1) (bound 3) g lim];exact zero
  · rw [h];exact noBit (bound 4) l lim
  rw [h,up,upper,s.widths _ (by omega),Nat.sub_self]
  rfl

theorem immediate (hb : 1<b) (pos : 0<x) (delay : 0<r)
    (hit : Ordinary.orbit b x (r+1)=b*x) (size : Ordinary.width b x=5) :
    Ordinary.rev b (Ordinary.orbit b x 1)=Ordinary.orbit b x 1 := by
  have s := schedule hb pos hit
  rw [Ordinary.width_eq hb] at size
  exact (times s size delay).mpr (firstBit delay (equations s delay size).half)

#print axioms times
#print axioms immediate
end SmallShift
