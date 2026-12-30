import ExtensionStrip
import DecimalProject

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

open DecimalSignal (legal actualCell passesBlock inputSum outputSum payload block
  projection_test inward)
variable {w : List Int} {lft rgt : Nat → Gate} {a₀ b₀ : Int}
variable {f : Nat → Int}

def follows (w : List Int) (lft rgt : Nat → Gate) (f : Nat → Int) :=
  ∀ i, i<w.length →
    actualCell (w[i]?.getD 1) (lft i) (rgt i) (f i) (f (i+1))

theorem walk : legal w lft rgt a₀ b₀ ↔
    ∃ f, f 0=a₀ ∧ f w.length=b₀ ∧ follows w lft rgt f := by
  induction w generalizing lft rgt a₀ with
  | nil =>
    simp only [legal,List.length_nil]
    exact ⟨fun e => ⟨fun _ => a₀,rfl,e,fun _ c => False.elim (by simp at c)⟩,
      fun ⟨_,p,q,_⟩ => p.symm.trans q⟩
  | cons d w ih =>
    rw [legal,List.length_cons]
    constructor
    · rintro ⟨a,h,t⟩
      obtain ⟨p,r,b,s⟩ := ih.mp t
      refine ⟨fun i => match i with | 0 => a₀ | j+1 => p j,rfl,b,?_⟩
      rintro (_|j) z
      · subst a;exact h
      exact s j (by simpa using z)
    rintro ⟨p,r,b,s⟩
    refine ⟨p 1,r ▸ s 0 (by simp),ih.mpr ⟨fun i => p (i+1),rfl,b,?_⟩⟩
    intro i h
    exact s (i+1) (by simpa using h)

/-- History of cuts at every depth, with only the time scale prescribed. -/
abbrev Grid := Nat → Nat → Gate
def radix (i : Nat) : Nat := (block[i%53]?.getD 1).toNat
def part (U : Grid) (r j i : Nat) : Gate := U (53*r+i) j

def entrance (U : Grid) (r j : Nat) :=
  inputSum (payload block (part U r j) (part U r (j+1)))

def exitSum (U : Grid) (r j : Nat) :=
  outputSum (payload block (part U r j) (part U r (j+1)))

def join (U : Grid) (r j : Nat) :=
  passesBlock (part U r j) (part U r (j+1)) ∧ exitSum U r j=entrance U (r+1) j

variable {U : Grid}

theorem len : block.length=53 := rfl

theorem scale (i : Nat) : radix i=1 ∨ radix i=10 := by
  have h : i%53<block.length := by rw [len];omega
  have a := DecimalSignal.block_safe.modes _ (List.getElem_mem h)
  rw [radix,List.getElem?_eq_getElem h,Option.getD_some]
  rcases a with e|e <;> rw [e] <;> decide

theorem scale_at (h : i<53) :
    radix (53*r+i)=(block[i]?.getD 1).toNat := by
  rw [radix,show (53*r+i)%53=i by omega]

/-- The last exit is unconstrained. There is no wrap in time. -/
structure Board (x n : Nat) (U : Grid) : Prop where
  valid : ∀ i, i<53*n → ∀ j, j≤W x+53*n → (U i j).good (radix i)
  first_cut : ∀ i, i<53*n → U i 0=first
  growth : ∀ i, i<53*n → radix i=10 → (U i 1).a=0 ∨ (U i 1).c=1
  initial : 0<n → ∀ j, j<W x+53*n → entrance U 0 j=pair ten x j
  passes : ∀ r, r<n → ∀ j, j<W x+53*n → passesBlock (part U r j) (part U r (j+1))
  handoff : ∀ r, r+1<n → ∀ j, j<W x+53*n → exitSum U r j=entrance U (r+1) j

def endAt (U : Grid) (n r j : Nat) :=
  if r<n then entrance U r j else exitSum U (n-1) j

def Piece (U : Grid) (n r j : Nat) (f : Nat → Int) :=
  f 0=endAt U n r j ∧ (r<n → f 53=endAt U n (r+1) j ∧
    follows block (part U r j) (part U r (j+1)) f)

variable {F : Nat → Nat → Nat → Int}

def Pieces (x n : Nat) (U : Grid) (F : Nat → Nat → Nat → Int) :=
  ∀ r j, j<W x+53*n → Piece U n r j (F r j)

theorem assemble (h : Board x n U) : ∃ F, Pieces x n U F := by
  have e (r j : Nat) : ∃ f, j<W x+53*n → Piece U n r j f := by
    by_cases k : j<W x+53*n
    · by_cases a : r<n
      · have g : endAt U n (r+1) j=exitSum U r j := by
          unfold endAt
          split
          · next u => exact (h.handoff r u j k).symm
          · rw [show n-1=r by omega]
        have l : legal block (part U r j) (part U r (j+1)) (endAt U n r j)
            (endAt U n (r+1) j) :=
          projection_test.mpr ⟨ite_eq_left a,g,h.passes _ a _ k⟩
        obtain ⟨f,u,v,t⟩ := walk.mp l
        exact ⟨f,fun _ => ⟨u,fun _ => ⟨v,t⟩⟩⟩
      exact ⟨fun _ => endAt U n r j,fun _ => ⟨rfl,fun u => False.elim (a u)⟩⟩
    exact ⟨fun _ => 0,fun p => False.elim (k p)⟩
  exact ⟨fun r j => Classical.choose (e r j),fun r j => Classical.choose_spec (e r j)⟩

def stitch (F : Nat → Nat → Nat → Int) (t j : Nat) : Int :=
  F (t/53) j (t%53)

theorem match_edge (b : Pieces x n U F) (a : r<n) (l : j<W x+53*n) (h : i≤53) :
    stitch F (53*r+i) j=F r j i := by
  unfold stitch
  by_cases e : i=53
  · subst i
    rw [show (53*r+53)/53=r+1 by omega,show (53*r+53)%53=0 by omega,
        (b (r+1) j l).1,((b r j l).2 a).1]
  rw [show (53*r+i)/53=r by omega,show (53*r+i)%53=i by omega]

def grid (U : Grid) (F : Nat → Nat → Nat → Int) : Sheet where
  D := radix
  G := U
  Q i j := (stitch F i j).toNat

theorem stitch_cell (b : Pieces x n U F) (g : Board x n U)
    (t : Nat) (s : t<53*n) (j : Nat) (l : j<W x+53*n) : cell (grid U F) t j := by
  obtain ⟨r,i,h,rfl⟩ : ∃ r i, i<53 ∧ t=53*r+i := ⟨t/53,t%53,by omega,by omega⟩
  have a : r<n := by omega
  have e := ((b r j l).2 a).2 i (by rw [len];exact h)
  obtain ⟨u,v,y,m,z,w⟩ := e
  refine ⟨scale _,g.valid _ s _ (by omega),g.valid _ s _ (by omega),v,y,?_⟩
  change Cell (radix (53*r+i)) (U _ j) (U _ (j+1))
    (stitch F (53*r+i) j).toNat v y ∧ (stitch F (53*r+i+1) j).toNat=v+y
  rw [scale_at h,match_edge b a l (by omega : i≤53),Nat.add_assoc,
      match_edge b a l (by omega : i+1≤53),z,w]
  rw [Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨m,rfl⟩

end DecimalExtension
