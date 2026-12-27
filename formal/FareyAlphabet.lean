import FareyOdd

/-! A coprime segment longer than uv+1 must use a single ordinary
adjacent pair in every base at least four. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 6000000

variable {b x y u v m w i j : Nat} {X Y : Word} {c d : Nat → Bool}

theorem every {R : Nat → Nat → Prop} (hu : 0<u) (hv : 0<v)
    (cop : Nat.Coprime u v) (p : Period X u) (q : Period Y v)
    (h : ∀ i, i<u*v → R (X i) (Y i)) : ∀ i j, R (X i) (Y j) := by
  have l : Period X (u*v) := fun t => Window.congruent p t v
  have r : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => Window.congruent q t u
  let P := fun s => ∀ i, R (X i) (Y (s+i))
  have z : P 0 := by
    intro i
    have a := h _ (Nat.mod_lt i (Nat.mul_pos hu hv))
    rwa [Nat.zero_add,←periodic_mod l i,←periodic_mod r i]
  have per (s) : P (s+v) ↔ P s := by
    unfold Period at q
    unfold P;simp only [show ∀ i,s+v+i=s+i+v from fun i => by omega,q]
  have step : Moves P u := by
    intro s a i
    have w := a (i+u)
    rwa [p,show s+(i+u)=s+u+i by omega] at w
  intro i j
  have a := cover hv cop.symm per 0 z step (j+i*(v-1)) i
  have f : i*(v-1)+i=v*i := by
    rw [Nat.mul_comm v,←Nat.mul_succ,show (v-1).succ=v by omega]
  rwa [Nat.add_assoc,f,Window.congruent q] at a

def Consecutive (X Y : Word) :=
  ∃ a, (∀ i, X i=a ∨ X i=a+1) ∧ (∀ i, Y i=a ∨ Y i=a+1)

theorem range (hb : 4≤b) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : ∀ i j, Near b (X i) (Y j))
    (e : X i=0) (f : Y j+1=b) {k : Nat} (r : X k=Y k) :
    (∀ t, X t=0 ∨ X t+1=b) ∧ (∀ t, Y t=0 ∨ Y t+1=b) := by
  have g (a z) := close (by omega : 3≤b) (dx a) (dy z) (h a z)
  have alt : X k=0 ∨ X k+1=b := by have := g i k;have := g k j;omega
  have left (a : Nat) (ha : Y a=0) (t) : X t=0 ∨ X t+1=b := by
    have := g t a;have := g t j;omega
  have right (a : Nat) (ha : X a+1=b) (t) : Y t=0 ∨ Y t+1=b := by
    have := g i t;have := g a t;omega
  rcases alt with l|l
  · have u := left k (by omega)
    obtain ⟨a,ne⟩ := differs nx
    rcases u a with d|d
    · exact ⟨u,right (a+1) (by have := u (a+1);omega)⟩
    exact ⟨u,right a d⟩
  have w := right k l
  obtain ⟨a,ne⟩ := differs ny
  rcases w a with d|d
  · exact ⟨left a d,w⟩
  exact ⟨left (a+1) (by have := w (a+1);omega),w⟩

theorem midNear (h : Near b x y) : Near b y x := by
  obtain ⟨a,d,A,D,r⟩ := h
  exact ⟨D,A,d,a,r.symm⟩

theorem shape (hb : 4≤b) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : ∀ i j, Near b (X i) (Y j))
    {k : Nat} (r : X k=Y k) :
    Consecutive X Y ∨ ((∀ t, X t=0 ∨ X t+1=b) ∧ (∀ t, Y t=0 ∨ Y t+1=b)) := by
  by_cases p : ∀ i j, X i≤Y j+1 ∧ Y j≤X i+1
  · obtain ⟨a,d,e,_⟩ := variation dx dy nx ny p
    exact .inl ⟨a,d,e⟩
  apply Or.inr
  apply Classical.byContradiction
  intro f
  apply p
  intro i j
  rcases close (by omega) (dx i) (dy j) (h i j) with t|t|t|⟨a,e⟩|⟨a,e⟩
  · omega
  · omega
  · omega
  · exact (f (range hb dx dy nx ny h a e r)).elim
  exact (f (range hb dy dx ny nx (fun a z => midNear (h z a)) a e r.symm).symm).elim

theorem sameBit (hb : 3≤b) (dx : x=0 ∨ x+1=b) (dy : y=0 ∨ y+1=b)
    {a f A F : Bool} (h : Column b x y a f A F) :
    (a=f ↔ A=F) ∧ (a=f → x=y) := by
  cases a <;> cases f <;> cases A <;> cases F <;> simp [Column] at h ⊢ <;> omega

theorem unique (hb : 3≤b) (dx : x=0 ∨ x+1=b) (dy : y=0 ∨ y+1=b)
    {a f A F : Bool} (ne : a≠f) (h : Column b x y a f A F)
    (l : a.toNat≤x+b*A.toNat) (r : x+b*A.toNat≤2*(b-1)+a.toNat) :
    (a=true ↔ y+1=b) ∧ (f=true ↔ y=0) := by
  cases a <;> cases f <;> cases A <;> cases F <;> simp [Column] at * <;> omega

theorem forced (hb : 3≤b) (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (nx : ¬FlatWord X)
    (ax : ∀ t, X t=0 ∨ X t+1=b) (ay : ∀ t, Y t=0 ∨ Y t+1=b)
    (h : Segment b X Y c d m) (hm : u*v<m) (i : Nat) (hi : i<m) :
    (c i=true ↔ Y i+1=b) ∧ (d i=true ↔ Y i=0) := by
  have eq (i) (t : i<m) := sameBit hb (ax i) (ay i) (h i t).1
  have all (j : Nat) (t : j≤m) : c 0=d 0 ↔ c j=d j := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (eq j (by omega)).1
  have ne : c i≠d i := by
    intro a
    have zero := (all i (by omega)).mpr a
    have g := every (R:=(·=·)) hu hv cop px py (fun j z =>
      (eq j (by omega)).2 ((all j (by omega)).mp zero))
    exact nx (fun j => (g j 0).trans (g 0 0).symm)
  obtain ⟨a,l,r⟩ := h i hi
  exact unique hb (ax i) (ay i) ne a l r

theorem openEnds (hb : 3≤b) (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (h : Segment b X Y c d m) (hm : u*v≤m) :
    ¬(c 0=c (u*v) ∧ d 0=d (u*v)) := by
  rintro ⟨e,f⟩
  have p : Period X (u*v) := fun t => Window.congruent px t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => Window.congruent py t u
  have g := sharedFactor hb hu hv px py dx dy nx ny
    (Window.closeLoop (Nat.mul_pos hu hv) p q hm h e f)
  rw [Nat.coprime_iff_gcd_eq_one.mp cop] at g;omega

theorem narrow (hb : 4≤b) (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (h : Segment b X Y c d m) (hm : u*v+2≤m) : Consecutive X Y := by
  have e := openEnds (by omega) hu hv cop px py dx dy nx ny h (by omega)
  have p : Period X (u*v) := fun t => Window.congruent px t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => Window.congruent py t u
  have t := Window.offset (by omega) p q dx dy h 0 (by omega)
  simp only [Nat.zero_add] at t
  obtain ⟨k,g⟩ : ∃ k, X k=Y k := by
    by_cases a : c 0=c (u*v)
    · exact ⟨1,(Window.offset (by omega) p q dx dy h 1 (by omega)).2.2
        (fun s => e ⟨a,t.2.1.mpr s⟩)⟩
    exact ⟨0,t.2.2 a⟩
  have near := every (R:=Near b) hu hv cop px py (fun j z =>
      ⟨_,_,_,_,(h j (by omega)).1⟩)
  rcases shape hb dx dy nx ny near g with a|⟨ax,ay⟩
  · exact a
  have w := forced (by omega) hu hv cop px py nx ax ay h (by omega)
  have z := w 0 (by omega)
  have s := w (u*v) (by omega)
  rw [show Y (u*v)=Y 0 by simpa using q 0] at s
  exact (e (by grind)).elim

end Ribbon.Farey
