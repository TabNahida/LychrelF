import SlowRound
import RunShell

/-! Exterior and padding blocks at all phases of a slow round. -/
namespace Slow
open Middle Coded RunShell RunCertificate
set_option maxHeartbeats 2300000
variable {b d x r t : Nat} {hb : 1<b}

def head (d : Nat) := d+(1-d)
def ends (b d : Nat) : PairBlock := ⟨2,1,b*head d+d,b*(d-1)+d⟩
def tile (b d : Nat) : PairBlock := if d=0 then ⟨1,0,b-1,0⟩ else ⟨1,0,0,b-1⟩
def out (b g : Nat) : RunShell.Cut := ⟨b*g,1,g⟩

theorem two (hb : 1<b) {a c : Nat} (u : a<b) (v : c<b) :
    fixedReverse b 1 2 (b*a+c) = b*c+a ∧ b*a+c < b^2 := by
  let w : Word b := [⟨a,u⟩,⟨c,v⟩]
  have e : value w=b*a+c := by simp [w,value,fromLow,Nat.add_comm]
  have f : value w.reverse=b*c+a := by simp [w,value,fromLow,Nat.add_comm]
  rw [← e,← f]
  exact ⟨fixed_correct hb (by decide) w rfl,EndpointGrowth.word_bound hb w⟩

theorem shape (hb : 1<b) (ok : d<b) :
    (ends b d).ok b ∧ (ends b d).outer b ∧ (ends b d).rx b=b*d+head d ∧
      (ends b d).ry b=b*d+(d-1) := by
  have u := two hb (by unfold head;omega : head d<b) ok
  have v := two hb (by omega : d-1<b) ok
  have a := Nat.le_mul_of_pos_right b (by unfold head;omega : 0<head d)
  refine ⟨⟨by change 2≤2^1; decide,u.2,v.2⟩,⟨by change 0<2; decide,?_,?_⟩,u.1,v.1⟩
  · simp only [ends,Nat.pow_one,show 2-1=1 from rfl];omega
  · change b*head d+d≠fixedReverse b 1 2 (b*(d-1)+d)
    rw [v.1]
    by_cases z : d=0
    · subst d;simp [head];omega
    · rw [show head d=d by unfold head;omega];omega

theorem smallTile (hb : 1<b) (d : Nat) : (tile b d).ok b := by
  unfold tile PairBlock.ok
  split <;> simp <;> omega

theorem tiny (hb : 1<b) {a : Nat} (l : a<b) :
    fixedReverse b 0 1 a = a := by
  have h := fixed_correct hb (w:=1) (d:=0) (by decide) [⟨a,l⟩] rfl
  simpa [value,fromLow] using h

theorem connect (hb : 1<b) (pow : 2^r=b) (lt : t<r) :
    Link b 1 zero (out b 0) (ends b (index t)) (ends b (index (t+1))) ∧
    Link b 1 (out b 0) (out b 0) (tile b (index t)) (tile b (index (t+1))) := by
  have h : 2^t<b := Nat.lt_of_lt_of_eq
    ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr lt) pow
  have a : 0<2^t := Nat.pow_pos (by decide)
  have i := clock t
  have p : index t < b := by omega
  have q := (shape hb p).2.2
  have u : head (index t)+index t=2^t := i.1
  have m := congrArg (b*·) u
  have n := congrArg (b*·) (show index t-1+index t=2^t-1 by omega)
  rw [Nat.mul_add] at m n
  have one := tiny hb (by omega : b-1<b)
  have nil := tiny hb (by omega : 0<b)
  constructor
  · rw [Link,q.1,q.2]
    simp only [zero,out,show index (t+1)=2^t by rfl,ends,Nat.mul_zero,Nat.one_mul,Nat.add_zero]
    rw [show head (2^t)=2^t by unfold head;omega]
    exact ⟨trivial,by omega,by omega⟩
  · rw [show index (t+1)=2^t by rfl]
    by_cases k : index t=0 <;>
      simp [Link,out,tile,k,PairBlock.rx,PairBlock.ry,one,nil] <;> omega

theorem finish (hb : 1<b) (pow : 2^r=b) :
    Link b b zero (out b 1) (ends b (index r)) (ends b 0) ∧
    Link b b (out b 1) (out b 1) (tile b (index r)) (tile b 0) := by
  have i := clock r
  have p : index r < b := by omega
  have a : index r ≠ 0 := by omega
  have q := (shape hb p).2.2
  have u : head (index r)+index r=b := i.1.trans pow
  have m := congrArg (b*·) u
  have n := congrArg (b*·) (show index r-1+index r+1=b by omega)
  simp only [Nat.mul_add,Nat.mul_one] at m n
  have one := tiny hb (by omega : b-1<b)
  have nil := tiny hb (by omega : 0<b)
  have id := congrArg (b*·) (show b-1+1=b by omega)
  rw [Nat.mul_add,Nat.mul_one] at id
  constructor
  · rw [Link,q.1,q.2]
    simp only [zero,out,ends,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      show head 0=1 by rfl,show 0-1=0 by rfl,Nat.pow_two]
    exact ⟨trivial,by omega,by omega⟩
  · simp only [Link,out,tile,ite_eq_right a,ite_true,PairBlock.rx,PairBlock.ry,
      one,nil,Nat.pow_one,Nat.mul_one]
    exact ⟨trivial,by omega,by omega⟩

#print axioms connect
#print axioms finish
end Slow
