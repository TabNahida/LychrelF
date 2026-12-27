import PalWeave

/-! Every palindrome in the language goes through 2y, 3y and 8y.
Only the input itself is a palindrome. -/
namespace TriplePal
open Coded Ordinary PowerBases PowerCuts PowerCuts.Strip RadixShift
set_option maxHeartbeats 1600000
variable {x : List Nat} {y : Nat}

def read (l : List Nat) := PowerBases.read 2 l
def five (a : Nat) := (triple a).reverse

theorem scalePacket (a : Nat) :
    read (triple a) = 3*read (packet a) ∧ read (five a) = 5*read (packet a) := by
  have pos := Nat.two_pow_pos a
  simp [read,five,triple,packet,readAppend,readRun two,size,symmRun,PowerBases.read,Nat.pow_add]
  omega

theorem scale (f : Nat → List Nat) (q : Nat)
    (val : ∀ a, read (f a) = q*read (packet a)) (len : ∀ a, (f a).length = a+8)
    (o : odd x) : (weave f blank x).length = (word x).length + 2 ∧
      read (weave f blank x) = q*read (word x) := by
  have z (i : Nat) : PowerBases.read 2 (blank i) = 0 := by
    exact Int.ofNat_inj.mp (zeroValue 2 i)
  unfold word
  unfold read at val ⊢
  induction x using pairInd with
  | nil => simp [odd] at o
  | singleton a => simp [weave,len,lenP,val]
  | cons a j l ih =>
    have w : odd l := by unfold odd at *; simp at o; omega
    obtain ⟨e,v⟩ := ih w
    simp only [weave,List.length_append,len,lenP,lenBlank,space,readAppend,val,z,e,v]
    rw [show j+((weave packet space l).length+2)=j+2+(weave packet space l).length by omega]
    constructor
    · omega
    · grind -verbose

theorem reverseTriple (o : odd x) (m : x.reverse=x) :
    read (out x) = 3*read (word x) ∧ read (out x).reverse = 5*read (word x) := by
  refine ⟨(scale triple 3 (fun i => (scalePacket i).1) lenT o).2,?_⟩
  have j := (scale five 5 (fun i => (scalePacket i).2)
    (fun i => by simp [five,lenT]) o).2
  have e : (fun i => (blank i).reverse) = blank := by funext i; simp [blank]
  rw [out,turn,m,e]
  simp only [show x.length%2=1 from o,↓reduceIte]
  exact j

theorem doubleRev (pos : 0 < y) : rev 2 (2*y) = rev 2 y := by
  change revAcc 2 (2*y) 0 = revAcc 2 y 0
  rw [revAcc,dite_eq_left ⟨two,by omega⟩]
  simp

theorem threeSteps (pos : 0 < y) (pal : rev 2 y = y) :
    orbit 2 y 1 = 2*y ∧ orbit 2 y 2 = 3*y ∧
      (orbit 2 y 3 = 8*y ↔ rev 2 (3*y) = 5*y) := by
  have a : orbit 2 y 1 = 2*y := by change y + rev 2 y = _; omega
  have b : orbit 2 y 2 = 3*y := by
    change orbit 2 y 1 + rev 2 (orbit 2 y 1) = _
    rw [a,doubleRev pos,pal]
    omega
  refine ⟨a,b,?_⟩
  change orbit 2 y 2 + rev 2 (orbit 2 y 2) = _ ↔ _
  rw [b]
  omega

theorem multiply (o : odd x) (m : x.reverse=x) :
    0 < read (word x) ∧ rev 2 (read (word x)) = read (word x) ∧
    rev 2 (3*read (word x)) = 5*read (word x) ∧
    (strip x).seed 2 = 8*read (word x) := by
  obtain ⟨pos,_,_,val⟩ := canonical two (wordOK x).1 (starts o).1
  obtain ⟨_,_,_,v⟩ := canonical two (outOK x).1 (starts o).2
  obtain ⟨a,c⟩ := reverseTriple o m
  rw [reverseWord o,m] at val
  refine ⟨pos,val,?_,?_⟩
  · rw [← a,← c]
    exact v
  · rw [Strip.seed,shiftWord o,readAppend,lenBlank]
    change read (word x)*8+0=_
    omega

theorem positive (o : odd x) (m : x.reverse=x) :
    VanLandingham.Lychrel 2 (read (word x)) ∧
    orbit 2 (read (word x)) 3 = 8*read (word x) := by
  obtain ⟨p,e,f,g⟩ := multiply o m
  obtain ⟨a,c,k⟩ := threeSteps p e
  have h := k.mpr f
  refine ⟨⟨p,?_⟩,h⟩
  intro i hi
  by_cases small : i < 3
  · rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [a,doubleRev p,e]; omega
    · rw [c,f]; omega
  rw [show i=3+(i-3) by omega,splitTime two,h,← g]
  exact ((equivalence two _).mp (strict two (r:=0) rfl (valid o m))).2 _

#print axioms positive
end TriplePal
