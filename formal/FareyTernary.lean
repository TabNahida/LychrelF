import FareyLane

/-! For two odd coprime periods, the loss in base three comes from
the lower and upper limits on the common digit sum. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 8000000

variable {u v i j r m n : Nat} {X Y : Word} {c d : Nat → Bool}

theorem compareSamples (dx : Digits 2 X) (dy : Digits 2 Y)
    (h : Views 3 X Y m) (hn : 2*n≤m) (i j : Nat) :
    total (sample i X) n≤total (sample j Y) n+1 ∧
      total (sample j Y) n≤total (sample i X) n+1 := by
  obtain ⟨c,d,w⟩ := h i j
  have t : Consecutive (Shift X i) (Shift Y j) :=
    ⟨0,fun s => by unfold Shift;have := dx (i+s);omega,
      fun s => by unfold Shift;have := dy (j+s);omega⟩
  have k := parityTotal (by decide) w t (show 0+2*n≤m by omega)
  have a : (c 0).toNat≤1 := by cases c 0 <;> decide
  have b : (c (2*n)).toNat≤1 := by cases c (2*n) <;> decide
  have g (W : Word) (i) : sample 0 (Shift W i)=sample i W := by
    funext j;unfold sample Shift;rw [Nat.zero_add]
  rw [g,g,Nat.zero_add] at k
  omega

theorem sumOnes (h : ∀ j,j<n → X j=1) : total X n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,h _ (by omega),ih (fun j t => h _ (by omega))]

theorem sumInside (h : X 0=0) (e : ∀ j, 0<j → j<n → X j=1)
    (p : 0<n) : total X n+1=n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · simp [z,total,h]
    rw [total,e n (by omega) (by omega),Nat.add_assoc]
    have := ih (fun j l t => e j l (by omega)) (by omega)
    omega

theorem slideSum (Y : Word) (i n : Nat) :
    total (sample (i+2) Y) n+Y i=total (sample i Y) n+Y (i+2*n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total]
    unfold sample at *
    rw [show i+2*(n+1)=i+2+2*n by omega];omega

theorem noHighRun (hu : 3≤u) (hv : u+2≤v) (p : Period X u) (q : Primitive Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (h : Views 3 X Y (u+v-2)) (odd : u%2=1)
    {g : Nat} (z : Zeros X i g) (a : g%2≠1) (s : Nat)
    (high : ∀ j, j≤g/2 → X (s+2*j)=1) : False := by
  let n := g/2
  have e : 2*n=g := by unfold n;omega
  have l := z.bound (by omega) p
  have r := z.pos
  have x : total (sample i X) (n+1)+1=n := by
    have t : total (sample i X) n+1=n := by
      apply sumInside (by exact z.start) _ (by omega)
      intro j j0 jn
      exact z.mid (2*j) (by omega) (by omega)
    rw [total,show sample i X n=0 by unfold sample;rw [e,z.stop],Nat.add_zero,t]
  have y : total (sample s X) (n+1)=n+1 := by
    apply sumOnes
    intro j jn
    exact high j (by omega)
  have len : 2*(n+1)≤u+v-2 := by omega
  have mid (j) : total (sample j Y) (n+1)=n := by
    have := compareSamples dx dy h len i j
    have := compareSamples dx dy h len s j
    omega
  have per : Period Y (2*(n+1)) := by
    intro j
    have := slideSum Y j (n+1)
    rw [mid,mid] at this;omega
  have := Nat.le_of_dvd (by omega : 0<2*(n+1)) (q.2 _ per)
  omega

theorem shortOdd (hu : 3≤u) (hv : u+2≤v) (p : Period X u) (q : Primitive Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y)
    (iso : ∀ i, X i=0 → X (i+1)=1) (h : Views 3 X Y (u+v-2))
    (odd : u%2=1) : OddGaps X := by
  intro i g z
  by_cases a : g%2=1
  · exact a
  exfalso
  apply noHighRun hu hv p q dx dy h odd z a (i+1)
  intro j hj
  by_cases t : 2*j=g
  · rw [t,show i+1+g=i+g+1 by omega,iso _ z.stop]
  rw [show i+1+2*j=i+(2*j+1) by omega]
  exact z.mid _ (by omega) (by omega)

theorem oddImpossible (hu : 3≤u) (hv : u+2≤v) (cop : Nat.Coprime u v) (odd : u%2=1) (ov : v%2=1)
    (px : Primitive X u) (py : Primitive Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (h : Segment 3 X Y c d m) (hm : u*v+u+v≤m+2) : False := by
  have nx := px.varied (by omega)
  have ny := py.varied (by omega)
  have a : Consecutive X Y := ⟨0,fun i => by have := dx i;omega,fun i => by have := dy i;omega⟩
  have v3 : 3≤v := by omega
  have w : Views 3 X Y (u+v-2) := views (by omega) (by omega) cop px.1 py.1 h (by omega)
  have iso := isolated hu hv odd ov cop px.1 py.1 dx dy nx ny h hm
  have xo := shortOdd hu hv px.1 py dx dy iso w odd
  obtain ⟨A,p,r⟩ := decodeBits (by omega) px.1 dx nx xo
  have yo := inheritOdd hu v3 px.1 py.1 dx dy nx r ov w
  obtain ⟨B,q,s⟩ := decodeBits (by omega) py.1 dy ny yo
  have d3 : Digits 3 X := fun i => by have := dx i;omega
  have e3 : Digits 3 Y := fun i => by have := dy i;omega
  have f := fixed (by decide) hu v3 cop px.1 py.1 d3 e3 nx a h hm
  have g := openEnds (by decide) (by omega) (by omega) cop px.1 py.1 d3 e3 nx ny h (by omega)
  have t := bitTotal (by decide) h a (show u*v≤m by omega)
  have xx : total X (u*v)=2*(v*total A u) := by
    rw [Nat.mul_comm u v,total_blocks px.1,evenMass p r,Nat.mul_left_comm]
  have yy : total Y (u*v)=2*(u*total B v) := by
    rw [total_blocks py.1,evenMass q s,Nat.mul_left_comm]
  rw [xx,yy] at t
  have flip : ∀ a b : Bool, a≠b → a.toNat+b.toNat=1 := by decide
  rcases f with a|a
  · have z := flip _ _ (show d 0≠d (u*v) from fun k => g ⟨a,k⟩)
    rw [a] at t;omega
  have z := flip _ _ (show c 0≠c (u*v) from fun k => g ⟨k,a⟩)
  rw [a] at t;omega

theorem shorter (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (le : u≤v) (can : Can 3 u v m) : m+3≤endAt u v := by
  obtain ⟨X,Y,c,d,dx,dy,x,y,h⟩ := can
  unfold endAt
  apply Classical.byContradiction
  intro e
  have a := threeLetters hu hv cop x y dx dy h (by omega)
  by_cases z : 2 ∣ u*v
  · have := evenBound (by decide) hu hv cop z x.1 y.1 dx dy
      (x.varied (by omega)) (y.varied (by omega)) a h
    unfold endAt at this;omega
  have o : u%2=1 ∧ v%2=1 := by
    have a : ¬2 ∣ u := fun e => z (Nat.dvd_mul_right_of_dvd e v)
    have b : ¬2 ∣ v := fun e => z (Nat.dvd_mul_left_of_dvd e u)
    omega
  have ne : u≠v := fun f => by
    have := cop.eq_one_of_dvd (by rw [f];exact Nat.dvd_refl _);omega
  have lt : u+2≤v := by omega
  obtain ⟨k,ax,ay⟩ := a
  have small : k≤1 := by
    obtain ⟨j,z⟩ := differs (x.varied (by omega))
    have := ax j;have := ax (j+1);have := dx j;have := dx (j+1)
    omega
  by_cases p : k=0
  · exact oddImpossible hu lt cop o.1 o.2 x y (fun i => by have := ax i;omega)
      (fun i => by have := ay i;omega) h (by omega)
  exact oddImpossible hu lt cop o.1 o.2 (barPrim dx x) (barPrim dy y)
    (fun i => by unfold bar;have := ax i;omega)
    (fun i => by unfold bar;have := ay i;omega)
    (complement (by decide) dx dy h) (by omega)

theorem threeExact (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v) :
    Can 3 u v m ↔ m+3≤endAt u v := by
  refine ⟨?_,baseline (by decide) hu hv cop⟩
  intro h
  rcases Nat.le_total u v with t|t
  · exact shorter hu hv cop t h
  rw [show endAt u v=endAt v u by unfold endAt;rw [Nat.mul_comm];omega]
  exact shorter hv hu cop.symm t (h.reverse (by omega) (by omega))

#print axioms threeExact
end Ribbon.Farey
