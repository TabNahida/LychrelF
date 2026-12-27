import RibbonTriples

/-! A certificate restricts the sliding triples to the component of
one observed triple. It also records incompatible pairs of triples. -/
namespace Ribbon
open Overlap
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
variable {X Y : Word} {u v a b n m z f r : Nat}

def includes (s : Nat → Bool) (n : Nat) : Bool :=
  (List.range 27).all fun i => !s i || n.testBit i

theorem included {s : Nat → Bool} (h : includes s n=true) (i) (l : i<27)
    (g : s i=true) : n.testBit i=true := by
  have t := List.all_eq_true.mp h i (List.mem_range.mpr l)
  simpa [g] using t

theorem Within.widen (dx : Digits 3 X) (h : Within X m) (g : includes m.testBit n=true) :
    Within X n := fun i => included g _ (tag_lt dx i) (h i)

theorem Within.impossible (h : Within X 0) : False := by
  have := h 0
  simp at this

/-- f contains the vertices reachable from the anchor z, r those also
able to return to z after at least one step. Overestimates are allowed. -/
def link (s : Nat → Bool) (z f r : Nat) : Bool :=
  f.testBit z && (List.range 27).all fun i =>
    !(s i && f.testBit i) || [0,1,2].all fun d =>
      let j := i%9*3+d
      !s j || (f.testBit j && (!(j==z || r.testBit j) || r.testBit i))

theorem follow {s : Nat → Bool} {i j : Nat} (c : link s z f r=true)
    (p : i<27) (q : j/3=i%9) (hi : s i=true) (hj : s j=true)
    (hf : f.testBit i=true) : f.testBit j=true ∧ (j=z ∨ r.testBit j=true → r.testBit i=true) := by
  obtain ⟨_,g⟩ := Bool.and_eq_true _ _ |>.mp c
  have h := List.all_eq_true.mp g i (List.mem_range.mpr p)
  simp only [hi,hf,Bool.and_true,Bool.not_true,Bool.false_or] at h
  have l : j%3 ∈ [0,1,2] := by simp; omega
  have e := List.all_eq_true.mp h _ l
  rw [show i%9*3+j%3=j by omega,hj] at e
  simp at e
  grind

theorem spread {P : Nat → Prop} (hu : 0<u) (px : Period X u)
    (step : ∀ i, P (tag X i) → P (tag X (i+1)))
    (e : ∃ i, P (tag X i)) : ∀ i, P (tag X i) := by
  obtain ⟨i,h⟩ := e
  exact cover hu (show Nat.Coprime u 1 by simp) (P:=fun i => P (tag X i))
    (fun i => by rw [periodic_tag px]) i h step

theorem reduceMask {s : Nat → Bool} (hu : 0<u) (px : Period X u)
    (dx : Digits 3 X) (anchor : Has X z) (c : link s z f r=true)
    (h : ∀ i, s (tag X i)=true) : Within X r := by
  have advance (i) := follow c (tag_lt dx i) (slide dx i) (h i) (h (i+1))
  obtain ⟨k,g⟩ := anchor
  have good := spread (P:=fun j => f.testBit j=true) hu px
    (fun i e => (advance i e).1) ⟨k,by rw [g]; exact (Bool.and_eq_true _ _ |>.mp c).1⟩
  have step (i) (e : ¬r.testBit (tag X i)=true) :
      tag X (i+1)≠z ∧ ¬r.testBit (tag X (i+1))=true :=
    ⟨fun a => e ((advance i (good i)).2 (.inl a)),
     fun a => e ((advance i (good i)).2 (.inr a))⟩
  intro i
  apply Classical.byContradiction
  intro e
  have t := spread (P:=fun j => j≠z ∧ ¬r.testBit j=true) hu px
    (fun i h => step i h.2) ⟨_,step i e⟩
  exact (t k).1 g

structure Panel (X Y : Word) (u v a b : Nat) : Prop where
  hu : 0<u
  hv : 0<v
  px : Period X u
  py : Period Y v
  dx : Digits 3 X
  dy : Digits 3 Y
  hx : Has X a
  hy : Has Y b
  fit : Windows X Y 3

theorem Panel.left (p : Panel X Y u v a b) (s f r : Nat)
    (h : includes (fun i => possible i b) s=true)
    (c : link s.testBit a f r=true) : Within X r :=
  reduceMask p.hu p.px p.dx p.hx c fun i =>
    included h _ (tag_lt p.dx i) (p.fit.possible p.dx p.dy ⟨i,rfl⟩ p.hy)

theorem Panel.right (p : Panel X Y u v a b) (s f r : Nat)
    (h : includes (possible a) s=true)
    (c : link s.testBit b f r=true) : Within Y r :=
  reduceMask p.hv p.py p.dy p.hy c fun i =>
    included h _ (tag_lt p.dy i) (p.fit.possible p.dx p.dy p.hx ⟨i,rfl⟩)

theorem Panel.branch (p : Panel X Y u v a b) (l : Within X m) (k : Within Y n)
    (x y f r g t : Nat) (d : possible x y=false)
    (l' : link (fun i => m.testBit i && i != x) a f r=true)
    (k' : link (fun i => n.testBit i && i != y) b g t=true)
    (first : Within X r → Patterns X Y)
    (second : Within Y t → Patterns X Y) : Patterns X Y := by
  by_cases hx : Has X x
  · have e (i) : tag Y i≠y := by
      intro eq
      have g := p.fit.possible p.dx p.dy hx (show Has Y y from ⟨i,eq⟩)
      simp [d] at g
    exact second (reduceMask p.hv p.py p.dy p.hy k' (fun i => by simp [k i,e i]))
  · have e (i) : tag X i≠x := fun g => hx ⟨i,g⟩
    exact first (reduceMask p.hu p.px p.dx p.hx l' (fun i => by simp [l i,e i]))

end Ribbon
