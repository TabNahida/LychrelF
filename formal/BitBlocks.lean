import BitSplice

/-! The two six-edge loops can be chosen independently. The
first and final fragments of a path are forced by its endpoints. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

abbrev Lang := List Nat → Prop

def words (n : Nat) (l r : Q) : Lang := fun xs => xs.length=n ∧ Path l xs r
def put (a : Nat) (L : Lang) : Lang := fun xs => ∃ ys,L ys ∧ a::ys=xs
def both (L R : Lang) : Lang := fun xs => L xs ∨ R xs
def nilWord : Lang := fun xs => xs=[]
def noneHere : Lang := fun _ => False

variable {l z r k : Q} {x : Nat}

theorem done (l : Q) : words 0 l l=nilWord := by
  funext xs;apply propext;cases xs <;> simp [words,Path,nilWord]

theorem missed (h : l≠r) : words 0 l r=noneHere := by
  funext xs;apply propext;cases xs <;> simp [words,Path,noneHere,h]

theorem single (h : x<2 ∧ ok l x ∧ hop l x=z ∧ ¬ok l (1-x)) :
    words (n+1) l r=put x (words n z r) := by
  obtain ⟨a,b,c,d⟩ := h
  funext xs;apply propext
  constructor
  · rintro ⟨t,p⟩
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨g,f,s⟩ := p
      have eq : y=x := by
        by_cases e : y=x
        · exact e
        exact (d (by rwa [show 1-x=y by omega])).elim
      subst y;rw [c] at s
      exact ⟨ys,⟨by simpa using t,s⟩,rfl⟩
  rintro ⟨ys,⟨t,p⟩,rfl⟩
  exact ⟨by simp [t],a,b,by rwa [c]⟩

theorem branch (h : ok l 0 ∧ ok l 1 ∧ hop l 0=z ∧ hop l 1=k) :
    words (n+1) l r=both (put 0 (words n z r)) (put 1 (words n k r)) := by
  obtain ⟨a,b,c,d⟩ := h
  funext xs;apply propext
  constructor
  · rintro ⟨t,p⟩
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨g,_,s⟩ := p
      rcases (show y=0 ∨ y=1 by omega) with rfl|rfl
      · rw [c] at s;exact .inl ⟨ys,⟨by simpa using t,s⟩,rfl⟩
      rw [d] at s;exact .inr ⟨ys,⟨by simpa using t,s⟩,rfl⟩
  rintro (⟨ys,⟨t,p⟩,rfl⟩|⟨ys,⟨t,p⟩,rfl⟩)
  · exact ⟨by simp [t],by decide,a,by rwa [c]⟩
  exact ⟨by simp [t],by decide,b,by rwa [d]⟩

private theorem from1022 (n : Nat) (r : Q) :
    words (n+1) (1,0,2,2) r=put 1 (words n (0,3,1,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1102 (n : Nat) (r : Q) :
    words (n+1) (1,1,0,2) r=put 0 (words n (1,2,0,0) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1132 (n : Nat) (r : Q) :
    words (n+1) (1,1,3,2) r=put 0 (words n (1,2,0,3) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1200 (n : Nat) (r : Q) :
    words (n+1) (1,2,0,0) r=put 1 (words n (1,3,0,1) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1203 (n : Nat) (r : Q) :
    words (n+1) (1,2,0,3) r=
      both (put 0 (words n (0,2,2,0) r)) (put 1 (words n (1,3,3,1) r)) :=
  branch (by unfold ok;decide +kernel)

private theorem from1233 (n : Nat) (r : Q) :
    words (n+1) (1,2,3,3) r=put 0 (words n (0,2,2,3) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1301 (n : Nat) (r : Q) :
    words (n+1) (1,3,0,1) r=put 0 (words n (2,2,1,0) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1322 (n : Nat) (r : Q) :
    words (n+1) (1,3,2,2) r=put 1 (words n (3,3,1,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from1331 (n : Nat) (r : Q) :
    words (n+1) (1,3,3,1) r=put 0 (words n (2,2,1,3) r) :=
  single (by unfold ok;decide +kernel)

private theorem from2002 (n : Nat) (r : Q) :
    words (n+1) (2,0,0,2) r=put 1 (words n (0,2,1,1) r) :=
  single (by unfold ok;decide +kernel)

private theorem from2210 (n : Nat) (r : Q) :
    words (n+1) (2,2,1,0) r=put 1 (words n (1,2,0,3) r) :=
  single (by unfold ok;decide +kernel)

private theorem from2213 (n : Nat) (r : Q) :
    words (n+1) (2,2,1,3) r=put 1 (words n (1,2,3,3) r) :=
  single (by unfold ok;decide +kernel)

private theorem from2302 (n : Nat) (r : Q) :
    words (n+1) (2,3,0,2) r=put 1 (words n (3,2,1,1) r) :=
  single (by unfold ok;decide +kernel)

private theorem from3113 (n : Nat) (r : Q) :
    words (n+1) (3,1,1,3) r=put 0 (words n (1,3,2,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from3211 (n : Nat) (r : Q) :
    words (n+1) (3,2,1,1) r=put 0 (words n (0,3,1,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from3312 (n : Nat) (r : Q) :
    words (n+1) (3,3,1,2) r=put 0 (words n (2,3,0,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from0012 (n : Nat) (r : Q) :
    words (n+1) (0,0,1,2) r=put 1 (words n (0,1,1,3) r) :=
  single (by unfold ok;decide +kernel)

private theorem from0113 (n : Nat) (r : Q) :
    words (n+1) (0,1,1,3) r=put 0 (words n (1,0,2,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from0211 (n : Nat) (r : Q) :
    words (n+1) (0,2,1,1) r=put 0 (words n (0,0,1,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from0220 (n : Nat) (r : Q) :
    words (n+1) (0,2,2,0) r=put 1 (words n (1,1,0,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from0223 (n : Nat) (r : Q) :
    words (n+1) (0,2,2,3) r=put 1 (words n (1,1,3,2) r) :=
  single (by unfold ok;decide +kernel)

private theorem from0312 (n : Nat) (r : Q) :
    words (n+1) (0,3,1,2) r=
      both (put 0 (words n (2,0,0,2) r)) (put 1 (words n (3,1,1,3) r)) :=
  branch (by unfold ok;decide +kernel)

def loops (L : Lang) : Lang :=
  both (put 0 (put 1 (put 0 (put 1 (put 0 (put 1 L))))))
       (put 1 (put 0 (put 1 (put 0 (put 1 (put 0 L))))))

def insert (L : Lang) : Nat → Lang
  | 0 => L
  | n+1 => loops (insert L n)

theorem roundA (n : Nat) (r : Q) :
    words (n+6) (0,3,1,2) r=loops (words n (0,3,1,2) r) := by
  rw [from0312,from2002,from0211,from0012,from0113,from1022,
    from3113,from1322,from3312,from2302,from3211];rfl

theorem roundB (n : Nat) (r : Q) :
    words (n+6) (1,2,0,3) r=loops (words n (1,2,0,3) r) := by
  rw [from1203,from0220,from1102,from1200,from1301,from2210,
    from1331,from2213,from1233,from0223,from1132];rfl

def tailA := put 1 (put 0 nilWord)
def tailB := put 1 (put 0 (put 1 nilWord))

@[simp] theorem zeroPut (x : Nat) : put x noneHere=noneHere := by
  funext xs; simp [put,noneHere]

@[simp] theorem leftNone (L : Lang) : both noneHere L=L := by
  funext xs;simp [both,noneHere]

theorem roundFive (n : Nat) :
    words (6*n+2) (0,3,1,2) (1,3,2,2)=insert tailA n := by
  induction n with
  | zero =>
    rw [show 6*0+2=2 by rfl,from0312,from2002,from3113,done,missed (by decide)]
    simp [tailA,insert]
  | succ n ih =>
    rw [show 6*(n+1)+2=6*n+2+6 by omega,roundA,ih,insert]

theorem roundOne (n : Nat) :
    words (6*n+3) (1,2,0,3) (1,2,3,3)=insert tailB n := by
  induction n with
  | zero =>
    rw [show 6*0+3=3 by rfl,from1203,from0220,from1102,from1331,from2213,done,
      missed (by decide)]
    simp [tailB,insert]
  | succ n ih =>
    rw [show 6*(n+1)+3=6*n+3+6 by omega,roundB,ih,insert]

def five (n : Nat) : Lang := put 0 (put 1 (put 0 (insert tailA n)))
def one (n : Nat) : Lang := put 1 (put 0 (put 1 (put 0 (insert tailB n))))

theorem spellingA (n : Nat) :
    words (6*n+5) (3,3,1,2) (1,3,2,2)=five n := by
  rw [from3312,from2302,from3211,roundFive];rfl

theorem spellingB (n : Nat) :
    words (6*n+7) (2,2,1,3) (1,2,3,3)=one n := by
  rw [from2213,from1233,from0223,from1132,roundOne];rfl

#print axioms spellingA
#print axioms spellingB
end Ribbon.Binary.Four
