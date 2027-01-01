import PellBandCount
import PellSlot
import Padded196

/-! Compare shifted middle blocks at the second addition. Including
a leading zero in the rightmost block is intentional. -/
namespace PellPack
open PellMiddle
open PellFront (T)
open PellCollar (path frame inside)
open Coded (value mirrorSum lead)
open Ordinary (rev orbit)
open DecimalDelay.Padded196 (start)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {a b g m : Nat} {w v : W} {P : W → Prop}

def nest : Nat → W → W
  | 0, v => v
  | g+1, v => pad 0 0 (nest g v)

theorem nest_len (g : Nat) (v : W) : (nest g v).length=2*g+v.length := by
  induction g with
  | zero => simp [nest]
  | succ g ih => rw [nest,length,ih]; omega

theorem nest_val (g : Nat) (v : W) : value (nest g v) = value v*10^g := by
  induction g with
  | zero => simp [nest]
  | succ g ih => rw [nest,val,ih,Nat.pow_succ]; simp [Nat.mul_assoc]

theorem nest_sum (g : Nat) (v : W) : mirrorSum (nest g v) = mirrorSum v*10^g := by
  induction g with
  | zero => simp [nest]
  | succ g ih => rw [nest,both,ih,Nat.pow_succ]; simp [Nat.mul_assoc]

theorem select (l : w.length=2*g+m) (e : path P a b g w) :
    ∃ v, v.length=m ∧ P v ∧ path (fun z => z=v) a b g w := by
  induction g generalizing a b w with
  | zero =>
    rw [path] at e
    exact ⟨w,by omega,e.2.2,by rw [path]; exact ⟨e.1,e.2.1,rfl⟩⟩
  | succ g ih =>
    obtain ⟨i,j,u,rfl⟩ := PellCut.unpad w (by omega)
    rw [length] at l
    rw [PellCollar.step] at e
    obtain ⟨p,q,h,r⟩ := e
    obtain ⟨v,n,c,z⟩ := ih (by omega) r
    refine ⟨v,n,c,?_⟩
    rw [PellCollar.step]
    exact ⟨p,q,h,z⟩

def row (u : W) := (887*scale u+value u)*1000+887

theorem first (g : Nat) (v y : W) (len : y.length=v.length) (s : mirrorSum v=value y) :
    T (start g v)=row (nest g y) := by
  have h := PellFinish.boxed [1,9,6] [1,9,6] (nest g v) (by decide)
  let u := nest g v
  change T ((196*scale u+value u)*1000+196) =
    (196*scale u+value u)*1000+196+((691*scale u+value u.reverse)*1000+691) at h
  have a : start g v=(196*scale u+value u)*1000+196 := by
    rw [DecimalDelay.Padded196.formula]
    unfold u
    rw [scale,nest_len,nest_val,Nat.pow_add 10 (2*g+v.length) 3,Nat.pow_add 10 g 3]
    grind
  have b : scale (nest g y)=scale u := by simp [scale,u,nest_len,len]
  have c : value (nest g y)=mirrorSum u := by rw [nest_val,← s,nest_sum]
  rw [a,h,row,b,c,mirrorSum]
  omega

theorem second (u : W) :
    T (row u) = (1675*scale u+mirrorSum u)*1000+1675 := by
  have h := PellFinish.boxed [8,8,7] [8,8,7] u (by decide)
  change T (row u) = (887*scale u+value u)*1000+887+
    ((788*scale u+value u.reverse)*1000+788) at h
  rw [h,mirrorSum]
  omega

def left (u : W) := (1675*scale u+value u)*10000+1675
def right (u : W) := (1676*scale u+value u)*10000+675

theorem match_sum (s : w.length=v.length) (r : mirrorSum w=mirrorSum v) :
    left w ≠ rev 10 (left w) ∧ right v ≠ rev 10 (right v) ∧ T (left w)=T (right v) := by
  have a := PellFinish.boxed [1,6,7,5] [1,6,7,5] w (by decide)
  have b := PellFinish.boxed [1,6,7,6] [0,6,7,5] v (by decide)
  change T (left w) = left w + ((5761*scale w+value w.reverse)*10000+5761) at a
  change T (right v) = right v + ((5760*scale v+value v.reverse)*10000+6761) at b
  have e : scale v=scale w := by simp [scale,s]
  have u : value w < scale w := EndpointGrowth.word_bound ten w
  have z : value v < scale v := EndpointGrowth.word_bound ten v
  unfold mirrorSum at r
  change left w + rev 10 (left w) = _ at a
  change right v + rev 10 (right v) = _ at b
  unfold T Middle.next left right at *
  omega

end PellPack
