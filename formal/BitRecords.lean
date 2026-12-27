import BitPlacement

/-! Read a specified pair from any allowable depth in an ordinary
binary sum. Its two words need not be exchanged or rotated. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

open Middle

def Located (X Y : Word) (n : Nat) :=
  ∃ t j,0<t ∧ 2*(j+n)≤width (b:=2) (by decide) t ∧ ∀ i,i<n →
    Middle.low (b:=2) (by decide) (Middle.next 2 t) (j+i)=X i ∧
    Middle.high (b:=2) (by decide) (Middle.next 2 t) (j+i+upper (b:=2) (by decide) t 0)=Y i

theorem locations (dx : Digits 2 X) (dy : Digits 2 Y) :
    Located X Y n ↔ ∃ c d,Segment 2 X Y c d n := by
  have hb : 1<2 := by decide
  constructor
  · rintro ⟨t,j,_,fit,e⟩
    let c := fun i => decide (lower hb t (j+i)=1)
    let d := fun i => decide (upper hb t (j+i)=1)
    have lc (i) : (c i).toNat=lower hb t (j+i) := by
      have f : lower hb t (j+i)≤1 := bit_bound hb _ _
      by_cases key : lower hb t (j+i)=1
      · simp [c,key]
      · simp [c,show lower hb t (j+i)=0 by omega]
    have hd (i) : (d i).toNat=upper hb t (j+i) := by
      have f : upper hb t (j+i)≤1 := bit_bound hb _ _
      by_cases key : upper hb t (j+i)=1
      · simp [d,key]
      · simp [d,show upper hb t (j+i)=0 by omega]
    refine ⟨c,d,?_⟩
    intro i hi
    have a : Middle.pair hb t (j+i)+lower hb t (j+i)=
        2*lower hb t (j+i+1)+Middle.low hb (Middle.next 2 t) (j+i) := Middle.column hb t (j+i)
    have z := high_column hb t (j+i) (by omega)
    have r : Middle.pair hb t (j+i)≤2*(2-1) := by
      unfold Middle.pair Middle.low Middle.high
      have := Middle.small hb (Coded.digits hb t) (j+i)
      have := Middle.small hb (Coded.digits hb t).reverse (j+i)
      omega
    obtain ⟨x,y⟩ := e i hi
    simp only [Column,lc,hd,← Nat.add_assoc]
    omega
  rintro ⟨c,d,h⟩
  obtain ⟨t,p,l,z,a⟩ := place dx dy h
  exact ⟨t,3,p,by omega,by simpa only [z,Nat.add_zero] using a⟩

abbrev Record := Nat × List Nat

def Occurs (v : Nat) (t : Record) :=
  ∃ X Y,Digits 2 X ∧ Digits 2 Y ∧ Primitive X 2 ∧ Primitive Y v ∧
    Located X Y (4*v) ∧ (X 0,sample Y 0 v)=t

def spec (v : Nat) (xs : List Nat) := ∃ a,Shown v a xs
def bitFlip (i : Nat) := if i<2 then 1-i else i
def flip (xs : List Nat) := xs.map bitFlip

theorem mapped (dy : Digits 2 Y) (i v) : sample (bar 2 Y) i v=flip (sample Y i v) := by
  induction v generalizing i with
  | zero => rfl
  | succ v ih =>
    rw [sample,ih,sample]
    simp [flip,bar,bitFlip,dy i]

theorem asFirst (dx : Digits 2 X) (px : Primitive X 2) (t : X 0=0) : X=first := by
  have h := unequalTwo px
  have y := dx 1
  funext i;rw [cycleTwo px.1 i];unfold first
  rcases (show i%2=0 ∨ i%2=1 by omega) with r|r <;> rw [r] <;> omega

theorem bothSigns (t : Record) :
    Occurs v t ↔ (∃ xs,spec v xs ∧ (0,xs)=t) ∨ (∃ xs,spec v xs ∧ (1,flip xs)=t) := by
  constructor
  · rintro ⟨X,Y,dx,dy,p,q,h,rfl⟩
    obtain ⟨c,d,m⟩ := (locations dx dy).mp h
    by_cases u : X 0=0
    · have e := asFirst dx p u;subst X
      exact .inl ⟨_,⟨_,_,_,_,dy,q,m,rfl,rfl⟩,rfl⟩
    have v0 : X 0=1 := by have := dx 0;omega
    have f := complement (by decide) dx dy m
    have e := asFirst (bar_digits (by decide) X) (barPrim dx p)
      (by unfold bar;rw [v0])
    rw [e] at f
    right
    refine ⟨_,⟨_,_,_,_,bar_digits (by decide) _,barPrim dy q,f,rfl,rfl⟩,?_⟩
    rw [←mapped (bar_digits (by decide) Y),show bar 2 (bar 2 Y)=Y by funext i;unfold bar;have := dy i;omega,v0]
  rintro (⟨_,⟨_,Y,c,d,dy,q,h,_,rfl⟩,rfl⟩|⟨_,⟨_,Y,c,d,dy,q,h,_,rfl⟩,rfl⟩)
  · exact ⟨_,_,dig,dy,prim,q,(locations dig dy).mpr ⟨_,_,h⟩,rfl⟩
  exact ⟨_,_,bar_digits (by decide) _,bar_digits (by decide) _,barPrim dig prim,barPrim dy q,
    (locations (bar_digits (by decide) _) (bar_digits (by decide) _)).mpr
      ⟨_,_,complement (by decide) dig dy h⟩,by rw [mapped dy];rfl⟩

#print axioms bothSigns
end Ribbon.Binary.Four
