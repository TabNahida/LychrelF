import PellBound

/-! A gap on each side of a three-digit centre. We prescribe carry
00 at the centre. This keeps the actual word odd in length. -/
namespace PellCollar
open PellMiddle
open Coded (mirrorSum value)
open PellCut (center sums)
open PellRows (face mark)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {a b g : Nat} {w : W}

def core := face [7] (fun w => w = [9])

def path (P : W → Prop) (a b : Nat) : Nat → W → Prop
  | 0, w => a = 0 ∧ b = 0 ∧ P w
  | g+1, w => ∃ l h, Edge (sums w 0) a b l h ∧ path P l h g (center 1 w)

def frame (P : W → Prop) (g : Nat) := mark [7,18,7] (path P 0 0 g)
abbrev band := path core
abbrev family := frame core

theorem step (P : W → Prop) (a b g : Nat) (w : W) (i j : D) :
    path P a b (g+1) (pad i j w) ↔ ∃ l h, Edge (i.val+j.val) a b l h ∧ path P l h g w := by
  have e : sums (pad i j w) 0 = i.val+j.val := by
    simp [sums,pad,Middle.atPos,Nat.add_comm]
    rfl
  rw [path,e,PellCut.middle,center]

def inside (c g : Nat) (a b : Nat) (w : W) :=
  ∃ u : W, u.length=w.length ∧ mirrorSum w+a = b*scale w+value u ∧
    mirrorSum u+1 = scale u+c*10^g

theorem realize_path {c d : Nat} {P : W → Prop}
    (base : ∀ v : W, v.length=d → P v → inside c 0 0 0 v)
    (len : w.length=2*g+d) (e : path P a b g w) : inside c g a b w := by
  induction g generalizing a b w with
  | zero =>
    rw [path] at e
    obtain ⟨rfl,rfl,h⟩ := e
    exact base w (by omega) h
  | succ g ih =>
    obtain ⟨i,j,v,rfl⟩ := PellCut.unpad w (by omega)
    rw [PellMiddle.length] at len
    obtain ⟨l,h,q,p⟩ := (step ..).mp e
    obtain ⟨u,sz,k,z⟩ := ih (by omega) p
    let s := i.val+j.val
    let x : D := ⟨(s+h)%10,by omega⟩
    let y : D := ⟨(s+a)%10,by omega⟩
    have sum : x.val+y.val=9 := (Nat.add_comm _ _).trans q.2.2.2.2
    refine ⟨pad x y u,by simp [sz],?_,?_⟩
    · have lo : l*10+y.val=s+a := by
        change l*10+(s+a)%10=s+a
        rw [← q.2.2.1]
        exact Nat.div_add_mod' _ _
      have hi : b*10+x.val=s+h := by
        change b*10+(s+h)%10=s+h
        rw [← q.2.2.2.1]
        exact Nat.div_add_mod' _ _
      have r := congrArg (· * scale v) hi
      rw [Nat.add_mul,Nat.add_mul] at r
      rw [both,val,show scale u=scale v by simp [scale,sz],
          show scale (pad i j v)=scale v*100 by simp [scale,Nat.pow_add]]
      change (s*scale v+mirrorSum v)*10+s+a =
        b*(scale v*100)+((x.val*scale v+value u)*10+y.val)
      grind
    · rw [both,sum,show scale (pad x y u)=scale u*100 by simp [scale,Nat.pow_add],
          Nat.pow_succ,← Nat.mul_assoc c]
      omega

theorem realize (len : w.length=2*g+3) (e : band a b g w) : inside 676 g a b w := by
  apply realize_path _ len e
  intro v h p
  obtain ⟨i,j,u,rfl⟩ := PellCut.unpad v (by omega)
  rw [core,PellRows.pair,face] at p
  obtain ⟨s,rfl⟩ := p
  refine ⟨[8,8,7],rfl,?_,by decide +kernel⟩
  rw [both,s]; rfl

end PellCollar
