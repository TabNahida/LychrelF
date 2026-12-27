import PalNumbers
import BinaryOverlap

/-! The short parent of y is 2y/3. Even widths starting at six,
and odd widths starting at fifteen, also admit a long parent. -/
namespace TriplePal
open PowerCuts PowerBases RadixShift Ordinary
set_option maxHeartbeats 2400000
variable {l x : List Nat} {y d : Nat}

def full (h : Nat) := RadixShift.run 2 (h+4)
def gap (h : Nat) := blank (h+4)
def third := weave full gap

theorem thirdOK (l : List Nat) :
    allowed 2 (third l) ∧ allowed 2 (weave gap full l) := by
  induction l with
  | nil => simp [third,weave,allowed]
  | cons a l ih =>
    rw [third,weave,weave,joint,joint]
    exact ⟨⟨validRun two _,ih.2⟩,validBlank two _,ih.1⟩

theorem thirdPal (o : odd l) (p : l.reverse=l) : (third l).reverse = third l := by
  have a : (fun h => (full h).reverse) = full := by funext h; simp [full,symmRun]
  have c : (fun h => (gap h).reverse) = gap := by funext h; simp [gap,blank]
  rw [third,turn,p,a,c]
  simp [show l.length%2=1 from o]

theorem thirdPos (o : odd l) : 0 < (third l).head?.getD 0 := by
  cases l with
  | nil => simp [odd] at o
  | cons a l => simp [third,weave,full,RadixShift.run,List.replicate_succ]

theorem white (h : Nat) : PowerBases.read 2 (blank h) = 0 :=
  Int.ofNat_inj.mp (zeroValue 2 h)

theorem byThree (o : odd l) :
    (word l).length = (third l).length + 2 ∧ read (word l) = 3*read (third l) := by
  have edge (h : Nat) : PowerBases.read 2 (packet h) = 3*PowerBases.read 2 (full h) := by
    have := Nat.two_pow_pos h
    simp [packet,full,readAppend,size,readRun two,Nat.pow_add,PowerBases.read]
    omega
  have fl (h : Nat) : (full h).length=h+4 := size _ _
  unfold word third read
  induction l using pairInd with
  | nil => simp [odd] at o
  | singleton a => simp [weave,lenP,fl,edge]
  | cons a j l ih =>
    have q : odd l := by unfold odd at *; simp at o; omega
    obtain ⟨e,c⟩ := ih q
    simp only [weave,List.length_append,lenP,fl,space,gap,lenBlank,readAppend,white,e,c,edge]
    rw [show j+2+((weave full gap l).length+2)=j+4+(weave full gap l).length by omega]
    constructor
    · omega
    · grind -verbose

def parent (d y : Nat) := ∃ a, 0<a ∧ width 2 a = d ∧ a+rev 2 a=y

theorem short (h : belongs y) :
    ∃ a, 0<a ∧ width 2 a=width 2 y-1 ∧ a+rev 2 a=y ∧ 3*a=2*y := by
  obtain ⟨l,o,p,rfl⟩ := (characterization _).mp h
  obtain ⟨e,c⟩ := byThree o
  have v := (thirdOK l).1
  have z := thirdPos o
  obtain ⟨a,_,_,eq⟩ := canonical two v z
  rw [thirdPal o p] at eq
  have w : width 2 (read (word l))=(word l).length :=
    (canonical two (wordOK l).1 (starts o).1).2.1
  have q : width 2 (2*read (third l)) = (third l).length+1 := by
    have valid : allowed 2 (third l ++ [0]) := joint.mpr ⟨v,by simp [allowed]⟩
    have lead : 0 < (third l ++ [0]).head?.getD 0 := by
      cases he : third l <;> simp [he] at z ⊢ <;> omega
    have u := (canonical two valid lead).2.1
    simpa [read,readAppend,PowerBases.read,Nat.mul_comm] using u
  refine ⟨2*read (third l),by unfold read; omega,by omega,?_,by omega⟩
  unfold read at c ⊢
  rw [doubleRev a]
  omega

theorem long (v : allowed 2 x) (h : 0 < x.head?.getD 0)
    (k : Nat) (length : d=2*x.length+k) (eq : y=read (x++blank k++x.reverse)) :
    parent d y := by
  let z := x++blank (k+x.length)
  have u : allowed 2 z := joint.mpr ⟨v,validBlank two _⟩
  have f : 0 < z.head?.getD 0 := by unfold z; cases x <;> simp_all
  obtain ⟨a,b,_,c⟩ := canonical two u f
  refine ⟨_,a,?_,?_⟩
  · rw [b,show z.length=x.length+(k+x.length) by simp [z]]
    omega
  · rw [c,eq]
    unfold z read
    have r (m : Nat) : (blank m).reverse=blank m := by simp [blank]
    simp only [List.reverse_append,r,readAppend,lenBlank,white,List.length_reverse,Nat.pow_add]
    grind -verbose

def pairedAt (d : Nat) := ∃ y, BinaryOverlap.parents d y ∧ rev 2 y=y ∧
  VanLandingham.Lychrel 2 y

theorem certify (o : odd l) (p : l.reverse=l) (len : cost l + 2 = d)
    (a : parent d (read (word l))) : pairedAt d := by
  have h := (characterization _).mpr ⟨_,o,p,rfl⟩
  have w := (length l o).trans len
  obtain ⟨z,hz,j,eq,_⟩ := short h
  rw [w] at j
  exact ⟨_,⟨w,a,z,hz,j,eq⟩,h.2.1,(original h).1⟩

theorem pairEven (n : Nat) : pairedAt (2*n+6) := by
  apply certify (l:=[2*n]) rfl rfl (by simp [cost])
  let x := [1,0] ++ RadixShift.run 2 (n+1)
  have v : allowed 2 x := joint.mpr ⟨by simp [allowed],validRun two _⟩
  have p : 0 < x.head?.getD 0 := by simp [x]
  apply long v p 0 (by simp [x,size]; omega)
  have z : RadixShift.run 2 (2*n+2) =
      RadixShift.run 2 (n+1) ++ RadixShift.run 2 (n+1) := by
    have rep (a b : Nat) : RadixShift.run 2 (a+b) =
        RadixShift.run 2 a ++ RadixShift.run 2 b := by
      induction a with
      | zero => simp [RadixShift.run]
      | succ a ih =>
        rw [Nat.succ_add]
        simp only [RadixShift.run,List.replicate_succ,List.cons_append] at ih ⊢
        rw [ih]
    rw [show 2*n+2=n+1+(n+1) by omega,rep]
  simp [x,word,weave,packet,z,symmRun,show blank 0=[] by rfl]

theorem pairOdd (n : Nat) : pairedAt (2*n+15) := by
  apply certify (l:=[0,2*n+1,0]) (by simp [odd]) (by simp) (by simp [cost])
  have v : allowed 2 (packet 0) := by simpa [word,weave] using (wordOK [0]).1
  have p : 0 < (packet 0).head?.getD 0 := by simp [packet]
  apply long v p (2*n+3) (by rw [lenP];omega)
  have m : (packet 0).reverse=packet 0 := by simp [packet,symmRun]
  simp [word,weave,space,m]

end TriplePal
