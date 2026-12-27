import BitDrift

/-! Align 100 and its following bit against all phases of the
other word. There are four nine-vertex graphs. After a finite
prefix, the rank stops decreasing and the high side repeats at 3. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {u v n i j : Nat} {X Y : Word} {A B : Shade} {s : Hue}

def Live (s t b : Hue) (w y : Nat) :=
  Allowed 1 y t b ∧ Allowed 0 y (1-t+s) b ∧
  Allowed 0 y (t-1+s) b ∧ Allowed w y (1-t) b

instance (s t b : Hue) (w y : Nat) : Decidable (Live s t b w y) := by
  unfold Live;infer_instance

def rank (s : Hue) (w : Nat) (t b : Hue) :=
  let r : List Nat :=
    if s=1 then
      if w=0 then [4,0,2,6,4,1,4,5,3] else [4,0,1,4,3,5,6,4,2]
    else
      if w=0 then [5,3,4,5,6,0,1,5,2] else [4,3,0,4,1,3,2,4,3]
  r[3*t.val+b.val]?.getD 0

def Level (s : Hue) (w : Nat) (t b : Hue) (y : Nat) :=
  rank s w (t+s) (num y-b)=rank s w t b

theorem falls : ∀ s : Hue,s≠0 → ∀ w : Fin 2,∀ t b : Hue,∀ y : Fin 2,
    Live s t b w y → rank s w (t+s) (num y-b)≤rank s w t b := by
  decide +kernel

theorem unique : ∀ s : Hue,s≠0 → ∀ w : Fin 2,∀ t b c : Hue,∀ y z : Fin 2,
    Live s t b w y → Level s w t b y →
    Live s t c w z → Level s w t c z →
    rank s w t b=rank s w t c → y.val=z.val := by
  unfold Level
  decide +kernel

theorem anchor (h : Phases X Y A B s) (a : Tone X A)
    (x : X 0=1) (z : X 1=0) (r : X 2=0) (j : Nat) :
    Live s (A 0+s*num j) (B j) (X 3) (Y j) := by
  have e := h 0 j
  have f := h 1 j
  have g := h 2 j
  have k := h 3 j
  have u : A 1=1-A 0 := by rw [a 0,x];rfl
  have t : A 2=0-(1-A 0) := by rw [a 1,z,u];rfl
  have l : A 3=1-A 0 := by rw [a 2,r,t];exact opposite _
  have calc0 : ∀ p s q : Hue,
      p+sig 0 (s*(q-num 0))=p+s*q ∧
      1-p+sig 1 (s*(q-num 1))=1-(p+s*q)+s ∧
      0-(1-p)+sig 2 (s*(q-num 2))=p+s*q-1+s ∧
      1-p+sig 3 (s*(q-num 3))=1-(p+s*q) := by decide +kernel
  obtain ⟨e0,e1,e2,e3⟩ := calc0 (A 0) s (num j)
  rw [x,e0] at e;rw [z,u,e1] at f;rw [r,t,e2] at g;rw [l,e3] at k
  exact ⟨e,f,g,k⟩

theorem stable (R : Nat → Nat) (d : ∀ i,R (i+1)≤R i) :
    ∃ n,∀ i,n≤i → R i=R n := by
  have h : ∀ k,∀ n,R n=k → ∃ m,∀ i,m≤i → R i=R m := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n e
      by_cases l : ∀ i,n≤i → R i=R n
      · exact ⟨n,l⟩
      apply Classical.byContradiction
      intro g;apply l
      intro i f
      have b : R i≤R n := by
        obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le f
        induction t with
        | zero => exact Nat.le_refl _
        | succ t it => exact Nat.le_trans (d (n+t)) (it (by omega))
      by_cases u : R i=R n
      · exact u
      exact (g (ih (R i) (by omega) i rfl)).elim
  exact h (R 0) 0 rfl

theorem fromTail (hv : 0<v) (p : Period X v) (q : ∀ i,n≤i → X (i+u)=X i) : Period X u := by
  intro i
  have h : n≤v*n := by simpa using Nat.mul_le_mul_right n hv
  have a := q (i+v*n) (by omega)
  rwa [show i+v*n+u=i+u+v*n by omega,Window.congruent p,Window.congruent p] at a

theorem anchored (hv : 0<v) (py : Period Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (a : Tone X A) (b : Tone Y B) (l : s≠0) (h : Phases X Y A B s)
    (x : X 0=1) (z : X 1=0) (r : X 2=0) : Period Y 3 := by
  let T := fun j => A 0+s*num j
  let R := fun j => rank s (X 3) (T j) (B j)
  have nextT (j : Nat) : T (j+1)=T j+s := by
    unfold T;rw [num_add]
    exact (show ∀ a s k : Hue,a+s*(k+num 1)=a+s*k+s by decide) _ _ _
  have e (j : Nat) : Live s (T j) (B j) (X 3) (Y j) := anchor h a x z r j
  have fall (j) : R (j+1)≤R j := by
    unfold R;rw [nextT,b j]
    exact falls s l ⟨_,dx 3⟩ _ _ ⟨_,dy j⟩ (e j)
  obtain ⟨m,u⟩ := stable R fall
  have lev (j) (g : m≤j) : Level s (X 3) (T j) (B j) (Y j) := by
    have f := (u (j+1) (by omega)).trans (u j g).symm
    unfold R at f;rw [nextT,b j] at f;exact f
  apply fromTail (n:=m) hv py
  intro j g
  have f := (u (j+3) (by omega)).trans (u j g).symm
  have q := e (j+3)
  have k := lev (j+3) (by omega)
  have same : T (j+3)=T j := by
    have y : num (j+3)=num j := Fin.ext (Nat.add_mod_right _ _)
    unfold T;rw [y]
  unfold R at f
  rw [same] at f q k
  exact unique s l ⟨_,dx 3⟩ (T j) _ _ ⟨_,dy (j+3)⟩ ⟨_,dy j⟩ q k (e j) (lev j g) f

#print axioms anchored
end Ribbon.Binary
