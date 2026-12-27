import FareyTilt

/-! With odd product period, a discrepancy of the carries runs on one
parity. On this parity, a zero forces the next low digit to be one.
The last possible pair at the right edge is handled separately. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 7000000

variable {i r j w m u v : Nat} {c d : Nat → Bool} {X Y : Word}

theorem variedLane (p : Period X w) (q : Period Y w)
    (dx : Digits 3 X) (dy : Digits 3 Y) (h : Segment 3 X Y c d m)
    (ne : c r≠c (r+w)) (eq : d r=d (r+w)) (l : w+i≤m) (a : i%2=r) :
    c i≠c (i+w) ∧ d i=d (i+w) := by
  have k (t : Nat) (lt : w+(r+2*t)≤m) :
      c (r+2*t)≠c (r+2*t+w) ∧ d (r+2*t)=d (r+2*t+w) := by
    induction t with
    | zero => simpa using And.intro ne eq
    | succ t ih =>
      have e := (offset (by decide) p q dx dy h (r+2*t) (by omega))
      have f := (offset (by decide) p q dx dy h (r+2*t+1) (by omega))
      rw [show r+2*(t+1)=r+2*t+1+1 by omega]
      have s := ih (by omega)
      exact ⟨fun z => s.1 (e.1.mpr (f.2.1.mpr z)),f.1.mp (e.2.1.mp s.2)⟩
  have z := k (i/2) (by omega)
  rwa [show r+2*(i/2)=i by omega] at z

theorem fromZero (dy : Digits 2 Y) (h : Segment 3 X Y c d m) (hi : i<m)
    (x : X i=0) (a : c i=true) : c (i+1)=true ∧ Y i=0 := by
  have := dy i
  obtain ⟨e,l,_⟩ := h i hi
  have z : (d (i+1)).toNat≤1 := by cases d (i+1) <;> decide
  rcases hw : c (i+1) with _|_ <;> cases hd : d i <;>
    simp [Column,x,a,hw,hd] at l e ⊢ <;> omega

def Doubled (c d : Nat → Bool) (w i : Nat) := c i≠c (i+w) ∧ d i=d (i+w)

theorem after (p : Period X w) (dx : Digits 2 X) (dy : Digits 2 Y)
    (h : Segment 3 X Y c d m) (ne : Doubled c d w i)
    (l : i+w<m) (a : X i=0) : c (i+1)=true ∧ c (i+1+w)=true := by
  have t : c (i+1)=c (i+1+w) := by
    rw [(bits dx dy h (show i<m by omega)).1,
      show i+1+w=i+w+1 by omega,(bits dx dy h l).1,ne.2]
  cases z : c i
  · have y : c (i+w)=true := by have := ne.1;grind
    have j := (fromZero dy h l ((p i).trans a) y).1
    rw [show i+w+1=i+1+w by omega] at j;exact ⟨t.trans j,j⟩
  have j := (fromZero dy h (i:=i) (by omega) a z).1
  exact ⟨j,t.symm.trans j⟩

theorem nextOne (p : Period X w) (q : Period Y w)
    (dx : Digits 2 X) (dy : Digits 2 Y) (h : Segment 3 X Y c d m)
    (ne : Doubled c d w i) (l : i+1+w<m) (a : X i=0) : X (i+1)≠0 := by
  have d3 : Digits 3 X := fun i => by have := dx i;omega
  have e3 : Digits 3 Y := fun i => by have := dy i;omega
  have f := (offset (by decide) p q d3 e3 h i (by omega)).1
  have g := (bits dx dy h l).1
  have k := (bits dx dy h (i:=i+1) (by omega)).1
  have t := after p dx dy h ne (by omega) a
  intro bad
  have j := (fromZero dy h (i:=i+1) (by omega) bad t.1).1
  have z := (fromZero dy h l ((p (i+1)).trans bad) t.2).1
  exact ne.1 (f.mpr (by rw [←k,←g,j,z]))

theorem adjacent (hu : 3≤u) (hv : u+2≤v) (odd : u%2=1) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Segment 3 X Y c d m)
    (hm : u*v+u+v≤m+3) (ov : v%2=1) (f : c 0=c (u*v) ∨ d 0=d (u*v))
    (i : Nat) (z : X i=0) (zz : X (i+1)=0) :
    v=u+2 ∧ i%u=u-1 ∧ u*v+u+v=m+3 := by
  have p : Period X (u*v) := fun t => congruent px t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => congruent py t u
  have d3 : Digits 3 X := fun i => by have := dx i;omega
  have e3 : Digits 3 Y := fun i => by have := dy i;omega
  have e := openEnds (by decide) (by omega) (by omega) cop px py d3 e3 nx ny h (by omega)
  have w := offset (by decide) p q d3 e3 h 0 (by omega)
  simp only [Nat.zero_add] at w
  obtain ⟨r,r1,l⟩ : ∃ r, r≤1 ∧ Doubled c d (u*v) r := by
    rcases f with y|y
    · exact ⟨1,by decide,fun g => e ⟨y,w.2.1.mpr g⟩,w.1.mp y⟩
    exact ⟨0,by decide,fun g => e ⟨by simpa using g,y⟩,by simpa using y⟩
  have lane (j : Nat) (t : j<2*u) (o : j%2=r) : Doubled c d (u*v) j :=
    variedLane p q d3 e3 h l.1 l.2 (by omega) o
  have good (j) (t : j<2*u) (o : j%2=r) (y : X j=0) (bad : X (j+1)=0) :
      v=u+2 ∧ j=2*u-1 ∧ u*v+u+v=m+3 := by
    have g := lane j t o
    by_cases b : j+1+u*v<m
    · have := nextOne p q dx dy h g b y;omega
    have a : v=u+2 := by omega
    by_cases edge : j+u*v=m
    · omega
    have prod := Nat.mul_pos (by omega : 0<u) (by omega : 0<v)
    let k := j+1-v
    have z1 := after p dx dy h g (by omega) y
    have z2 := (fromZero dy h (i:=j+1) (by omega) bad z1.1).2
    rw [show j+1=k+v by unfold k;omega,py] at z2
    have g' := lane k (by unfold k;omega) (by unfold k;omega)
    have x := (offset (by decide) p q d3 e3 h k (by unfold k;omega)).2.2 g'.1
    have v' := nextOne p q dx dy h g' (by unfold k;omega) (x.trans z2)
    rw [show j=k+1+u by unfold k;omega,px] at y
    exact (v' y).elim
  have d := Nat.mod_lt i (by omega : 0<u)
  have j := periodic_mod px i
  have t : X (i%u+1)=X (i+1) := by
    rw [←periodic_mod px (i%u+1),Nat.mod_add_mod,periodic_mod px]
  rw [←t] at zz
  by_cases o : i%u%2=r
  · have := good (i%u) (by omega) o (j.trans z) zz
    omega
  have g := good (i%u+u) (by omega) (by omega) (by rw [px,j,z])
    (by rw [show i%u+u+1=i%u+1+u by omega,px,zz])
  omega

theorem isolated (hu : 3≤u) (hv : u+2≤v) (odd : u%2=1) (ov : v%2=1)
    (cop : Nat.Coprime u v) (px : Period X u) (py : Period Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Segment 3 X Y c d m)
    (hm : u*v+u+v≤m+2) (i : Nat) (z : X i=0) : X (i+1)=1 := by
  have d3 : Digits 3 X := fun i => by have := dx i;omega
  have e3 : Digits 3 Y := fun i => by have := dy i;omega
  have a : Consecutive X Y := ⟨0,fun i => by have := dx i;omega,fun i => by have := dy i;omega⟩
  have f := fixed (by decide) hu (by omega) cop px py d3 e3 nx a h hm
  have := adjacent hu hv odd cop px py dx dy nx ny h (by omega) ov f i z
  have := dx (i+1)
  omega

end Ribbon.Farey
