import PacketCubic

/-! The cubic base simultaneously admits every width from twelve
on. Each symmetric choice avoids palindromes before the shift. -/
namespace Packets.Cubic
open PowerCuts PowerCuts.Strip PowerBases Ordinary
set_option maxHeartbeats 2600000
variable {b r s t i q : Nat}

def block (b s t i : Nat) :=
  body b (2^i*(2*s+3)) (2^i*(2*t)) (2^i*(2*(s+t+2)+1))

theorem bounds (lo : 2≤t) (lt : t<s) (hi : 2^r*(2*(s+t+2)+1)<b) (le : i≤r) :
    0<2^i*(2*t) ∧ 2^i*(2*t)<2^i*(2*s+3) ∧
    2^i*(2*s+3)<2^i*(2*(s+t+2)+1) ∧ 2^i*(2*(s+t+2)+1)<b :=
  ⟨Nat.mul_pos (Nat.two_pow_pos i) (by omega),
   Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos i),
   Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos i),
   Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)) hi⟩

theorem wind (hb : 1<b) (lo : 2≤t) (lt : t<s) (small : 2*(s+t+2)+1<b)
    (hi : 2^r*(2*(s+t+2)+1)<b) (le : i≤r) :
    orbit b (root b (start b s t)) (i+2)=root b (block b s t i) := by
  induction i with
  | zero =>
    have e := openStep hb lo lt small
    change orbit b (orbit b (root b (start b s t)) 1) 1=_
    rw [e,enter hb lo lt small]
    simp [block]
  | succ i ih =>
    obtain ⟨h,k,l,_⟩ := bounds lo lt hi (show i≤r by omega)
    have u := (bounds lo lt hi le).2.2.2
    rw [Nat.pow_succ',Nat.mul_assoc] at u
    change orbit b (orbit b (root b (start b s t)) (i+2)) 1=_
    rw [ih (by omega)]
    simp only [block,Nat.pow_succ',Nat.mul_assoc 2 (2^i)]
    exact double hb h k l u

theorem result (hb : 1<b) (lo : 2≤t) (lt : t<s) (a : 2*(2^r*(2*s+3))=b+1)
    (c : 2*(2^r*(2*t))+s=b+1) (d : 2*(2^r*(2*(s+t+2)+1))+t=2*b)
    (l : Strip) (sym : l.flip=l) :
    let n := seed b (start b s t) l
    0<n ∧ width b n=span 6 l ∧ orbit b n (r+3)=b*n ∧
      ∀ i, i<r+3 → rev b (orbit b n i) ≠ orbit b n i := by
  have hi : 2^r*(2*(s+t+2)+1)<b := by omega
  have small : 2*(s+t+2)+1<b := by
    have := Nat.mul_le_mul_right (2*(s+t+2)+1) (show 1≤2^r from Nat.two_pow_pos r)
    omega
  have hit : orbit b (root b (start b s t)) (r+3)=b*root b (start b s t) := by
    change orbit b (orbit b _ (r+2)) 1=_
    rw [wind hb lo lt small hi (Nat.le_refl r)]
    exact close hb lo lt small a c d
  have init := initial hb lo lt small
  obtain ⟨pos,w,hit',times⟩ := transport hb init.1 hit l sym
  refine ⟨pos,w,hit',?_⟩
  intro i h eq
  have ab := (times i h).mp eq
  match i with
  | 0 => exact init.2 ab
  | 1 =>
    rw [openStep hb lo lt small] at ab
    exact (second hb lo lt small).2 ab
  | i+2 =>
    have le : i≤r := by omega
    obtain ⟨x,y,z,u⟩ := bounds lo lt hi le
    rw [wind hb lo lt small hi le] at ab
    exact (middle hb x y z u).2 ab

def radix (q : Nat) := (4*q+3)*(2*q)*(8*q+1)-1
def digits (q : Nat) := start (radix q) (16*q*q+14*q) (16*q*q+10*q-2)

theorem parameters (p : 0<q) :
    let b := radix q
    let s := 16*q*q+14*q
    let t := 16*q*q+10*q-2
    1<b ∧ 2≤t ∧ t<s ∧ 2*(q*(2*s+3))=b+1 ∧
    2*(q*(2*t))+s=b+1 ∧ 2*(q*(2*(s+t+2)+1))+t=2*b := by
  dsimp only [radix]
  have f : 3≤(4*q+3)*(2*q)*(8*q+1) := by
    have h := Nat.le_mul_of_pos_right (4*q+3) (by omega : 0<2*q)
    have := Nat.le_mul_of_pos_right ((4*q+3)*(2*q)) (by omega : 0<8*q+1)
    omega
  generalize h : (4*q+3)*(2*q)*(8*q+1)-1=b
  generalize z : 16*q*q+10*q-2=t
  have a : b+1=(4*q+3)*(2*q)*(8*q+1) := by omega
  have e : t+2=16*q*q+10*q := by omega
  have g : b+1=2*(q*(2*(16*q*q+14*q)+3)) := by rw [a];grind -verbose
  refine ⟨by omega,by omega,by omega,g.symm,?_,?_⟩
  · rw [a]
    grind -verbose
  grind -verbose

theorem family (r : Nat) (l : Strip) (sym : l.flip=l) :
    let b := radix (2^r)
    let n := seed b (digits (2^r)) l
    0<n ∧ width b n=span 6 l ∧ orbit b n (r+3)=b*n ∧
      ∀ i, i<r+3 → rev b (orbit b n i) ≠ orbit b n i := by
  obtain ⟨hb,lo,lt,h,k,v⟩ := parameters (Nat.two_pow_pos r)
  exact result hb lo lt h k v l sym

#print axioms family
end Packets.Cubic
