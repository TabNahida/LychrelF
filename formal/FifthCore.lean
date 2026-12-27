import FifthWalk

/-! Read five opposite pairs, keeping the rest at fixed width, including its leading zeros. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

open Coded

structure Core (b : Nat) where
  a : Fin b
  inside : Word b
  e : Fin b

def Core.word (p : Core b) := [p.a] ++ (p.inside ++ [p.e])
def Core.sum (p : Core b) := p.a.val+p.e.val

theorem coreOf {w : Word b} (len : 2≤w.length) : ∃ p : Core b, p.word=w := by
  match w with
  | [] => simp at len
  | a::tail =>
    have ht : 1≤tail.reverse.length := by simp at len ⊢;omega
    have rev : tail=tail.reverse.reverse := by simp
    generalize tail.reverse=u at ht rev
    match u with
    | [] => simp at ht
    | e::d => exact ⟨⟨a,d.reverse,e⟩,by simp [Core.word,rev]⟩

theorem onePair (a e : Fin b) (d : Word b) :
    value ([a] ++ (d ++ [e])) = (a.val*b^d.length+value d)*b+e.val := by
  rw [value_append,value_append]
  have single (i : Fin b) : value [i]=i.val := by simp [value,fromLow]
  simp only [single,List.length_append,List.length_cons,List.length_nil,Nat.pow_succ,Nat.pow_zero]
  grind

theorem Core.emit (hb : 1<b) (p : Core b) (ff : f≤1) :
    ∃ (v : Core b) (k i m : Nat), k≤1 ∧ v.word.length=p.word.length ∧
      mirrorSum p.word+f=value v.word+b^p.word.length*k ∧
      Gate b p.sum k f i m ∧ p.sum+f=v.e.val+b*m ∧ p.sum+i=v.a.val+b*k := by
  have ps : p.sum+1<2*b := by unfold sum;omega
  obtain ⟨e,m,mm,lo⟩ := column (n:=p.sum+f) hb (by omega)
  obtain ⟨v,i,len,ii,inside⟩ := mid_column hb p.inside m mm
  obtain ⟨a,k,kk,hi⟩ := column (n:=p.sum+i) hb (by omega)
  refine ⟨⟨a,v,e⟩,k,i,m,kk,?_,?_,gateOf ps ff ii kk mm lo hi,lo,hi⟩
  · simp [word,len]
  · have rev : p.word.reverse=[p.e] ++ (p.inside.reverse ++ [p.a]) := by simp [word]
    have length : p.word.length=p.inside.length+2 := by simp [word]
    rw [mirrorSum,rev,length,Nat.pow_add]
    simp only [word,onePair,len,List.length_reverse]
    unfold sum at lo hi
    unfold mirrorSum at inside
    grind

theorem emitFive (hb : 1<b) (p : Shell b) (g : Core b) (middle : p.middle=g.word)
    (ff : f≤1) :
    ∃ (v : Shell b) (u : Core b) (k i m h n j l : Nat),
      k≤1 ∧ v.word.length=p.word.length ∧ v.middle=u.word ∧
      mirrorSum p.word+f=value v.word+b^p.word.length*k ∧
      Gate b p.s k f i m ∧ Gate b p.q i m h n ∧ Gate b g.sum h n j l ∧
      p.s+f=v.e.val+b*m ∧ p.s+i=v.a.val+b*k ∧
      p.q+m=v.d.val+b*n ∧ p.q+h=v.c.val+b*i ∧
      g.sum+n=u.e.val+b*l ∧ g.sum+j=u.a.val+b*h := by
  have ps : p.s+1<2*b := by unfold Shell.s;omega
  have pq : p.q+1<2*b := by unfold Shell.q;omega
  obtain ⟨e,m,mm,lo⟩ := column (n:=p.s+f) hb (by omega)
  obtain ⟨d,n,nn,bot⟩ := column (n:=p.q+m) hb (by omega)
  obtain ⟨mid,h,j,l,hh,len,v,G,L,H⟩ := g.emit hb nn
  obtain ⟨c,i,ii,top⟩ := column (n:=p.q+h) hb (by omega)
  obtain ⟨a,k,kk,hi⟩ := column (n:=p.s+i) hb (by omega)
  refine ⟨⟨a,c,mid.word,d,e⟩,mid,k,i,m,h,n,j,l,kk,?_,rfl,?_,gateOf ps ff ii kk mm lo hi,
             gateOf pq mm hh ii nn bot top,G,lo,hi,bot,top,L,H⟩
  · simp [Shell.word,len,middle]
  · rw [p.sum,middle,innerSum lo bot v top hi]
    have length : p.word.length=g.word.length+4 := by simp [Shell.word,middle]
    rw [length,Nat.pow_add]
    simp only [Shell.word,four_sides,len]

structure Plate (b : Nat) extends Board b where
  core : Core b
  link : inside.middle=core.word

def Plate.frame (p : Plate b) : Frame := ⟨p.rim,p.core.sum⟩

theorem Plate.last (p : Plate b) : p.frame.w+1<2*b := by
  change p.core.a.val+p.core.e.val+1<2*b
  omega

theorem plateOf {w : Word b} (len : 10≤w.length) (pos : 0<Coded.lead w) :
    ∃ p : Plate b, p.panel.word=w := by
  obtain ⟨p,hp⟩ := boardOf (w:=w) (by omega) pos
  have l : p.panel.word.length=p.inside.middle.length+8 := by
    simp [Board.panel,Panel.word,Shell.word]
  obtain ⟨g,hg⟩ := coreOf (w:=p.inside.middle) (by rw [hp] at l;omega)
  exact ⟨⟨p,g,hg.symm⟩,hp⟩
end MersenneRate
