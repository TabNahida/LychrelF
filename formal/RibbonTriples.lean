import RibbonLarge

/-! Check the compatibility of two blocks of three ternary digits.
A block has code 9x+3y+z. The masks below describe sliding triples. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
variable {X Y : Word} {u v x y m n a : Nat} {p r : State}

/-- Every pair of offsets works for exactly n tested columns.
Extensions beyond n need not exist. -/
def Windows (X Y : Word) (n : Nat) :=
  ∀ s t, ∃ p : Nat → State, ∀ i, i<n →
    Line 3 (Shift X s i) (Shift Y t i) (p i) (p (i+1))

theorem Free.finite (h : Free 3 X Y) (n : Nat) : Windows X Y n := by
  intro s t
  obtain ⟨p,g⟩ := h s t
  exact ⟨p,fun i _ => g i⟩

theorem Windows.cut (h : Windows X Y n) (e : m≤n) : Windows X Y m := by
  intro s t
  obtain ⟨p,g⟩ := h s t
  exact ⟨p,fun i l => g i (by omega)⟩

theorem Windows.flip (dx : Digits 3 X) (dy : Digits 3 Y) (h : Windows X Y n) :
    Windows (bar 3 X) (bar 3 Y) n := by
  intro s t
  obtain ⟨p,g⟩ := h s t
  exact ⟨fun i => opposite (p i), fun i e => (g i e).bar' (by decide) (dx _) (dy _)⟩

def tag (X : Word) (i : Nat) := 9*X i+3*X (i+1)+X (i+2)
def Has (X : Word) (a : Nat) := ∃ i, tag X i=a
def Within (X : Word) (m : Nat) := ∀ i, m.testBit (tag X i)=true

def pul : Nat := 4273184
def revPul : Nat := 2188304
def alternating : Nat := 1032
def rotating : Nat := 2163744

def Patterns (X Y : Word) :=
  Within X alternating ∨ Within Y alternating ∨
  (Within X rotating ∧ Within Y rotating) ∨
  (Within X pul ∧ Within Y pul) ∨
  (Within X revPul ∧ Within Y revPul)

theorem tag_lt (dx : Digits 3 X) (i : Nat) : tag X i<27 := by
  unfold tag
  have := dx i
  have := dx (i+1)
  have := dx (i+2)
  omega

theorem slide (dx : Digits 3 X) (i) : tag X (i+1)/3=tag X i%9 := by
  unfold tag
  rw [show i+1+1=i+2 by omega]
  have := dx i
  have := dx (i+1)
  have := dx (i+2)
  have := dx (i+1+2)
  omega

theorem periodic_tag (px : Period X u) : Period (tag X) u := by
  intro i
  unfold tag
  rw [show i+u+1=i+1+u by omega,show i+u+2=i+2+u by omega,px,px,px]

theorem anchor (hu : 0<u) (px : Period X u) (nx : ¬FlatWord X)
    (dx : Digits 3 X) (xx : ∃ i,X i=0) :
    ∃ a, Has X a ∧ (a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8) := by
  obtain ⟨i,e,f⟩ := zero_exit hu px nx xx
  refine ⟨_,⟨i,rfl⟩,?_⟩
  unfold tag
  have := dx (i+1)
  have := dx (i+2)
  omega

instance (b x y : Nat) (p r : State) : Decidable (Line b x y p r) :=
  by unfold Line;infer_instance

theorem Line.unique {t : State} (h : Line 3 x y p r) (e : Line 3 x y p t) : r=t := by
  have := h.1
  have := e.1
  have := upBit r
  have := upBit t
  apply Fin.ext
  rw [code r,code t]
  rcases show down r≤down t ∨ down t<down r by omega with g|g <;> omega

def next (x y : Nat) (p : State) : Option State :=
  if Line 3 x y p 0 then some 0 else if Line 3 x y p 1 then some 1 else
  if Line 3 x y p 2 then some 2 else if Line 3 x y p 3 then some 3 else none

theorem states (p : State) : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by revert p;decide

theorem Line.next (h : Line 3 x y p r) : Ribbon.next x y p=some r := by
  unfold Ribbon.next
  split
  · exact congrArg some (Line.unique (by assumption) h)
  split
  · exact congrArg some (Line.unique (by assumption) h)
  split
  · exact congrArg some (Line.unique (by assumption) h)
  split
  · exact congrArg some (Line.unique (by assumption) h)
  rcases states r with rfl|rfl|rfl|rfl <;> contradiction

def path (x y : Nat) (p : State) : Bool :=
  match next (x/9) (y/9) p with
  | none => false
  | some r =>
    match next (x/3%3) (y/3%3) r with
    | none => false
    | some t => (next (x%3) (y%3) t).isSome

def possible (x y : Nat) : Bool := path x y 0 || path x y 1 || path x y 2 || path x y 3

theorem decode (dx : Digits 3 X) (i) :
    tag X i/9=X i ∧ tag X i/3%3=X (i+1) ∧ tag X i%3=X (i+2) := by
  unfold tag
  have := dx (i+1)
  have := dx (i+2)
  omega

theorem Windows.possible (h : Windows X Y 3) (dx : Digits 3 X) (dy : Digits 3 Y)
    (l : Has X x) (g : Has Y y) : Ribbon.possible x y=true := by
  obtain ⟨i,rfl⟩ := l
  obtain ⟨j,rfl⟩ := g
  obtain ⟨w,e⟩ := h i j
  obtain ⟨a,b,c⟩ := decode dx i
  obtain ⟨d,f,k⟩ := decode dy j
  have t : path (tag X i) (tag Y j) (w 0)=true := by
    have l := (e 0 (by decide)).next
    have m := (e 1 (by decide)).next
    have n := (e 2 (by decide)).next
    unfold Shift at l m n
    simp only [Nat.add_zero] at l
    unfold path
    rw [a,b,c,d,f,k,l]
    change (match Ribbon.next (X (i+1)) (Y (j+1)) (w 1) with
      | none => false
      | some s => (Ribbon.next (X (i+2)) (Y (j+2)) s).isSome)=true
    rw [m]
    exact show (Ribbon.next (X (i+2)) (Y (j+2)) (w 2)).isSome=true by rw [n]; rfl
  rcases states (w 0) with a|a|a|a <;> rw [a] at t <;> simp [Ribbon.possible,t]

end Ribbon
