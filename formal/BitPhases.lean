import BitTones

/-! Independent phases are impossible. At an occurrence of zero
the potentials move either along a loop at zero or between 1 and 2.
Both directions of any used edge occur in a periodic walk. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {u v n i j : Nat} {X Y : Word} {A B : Shade}

theorem align (hv : 0<v) (cop : Nat.Coprime u v) (i j : Nat) :
    ∃ k,(i+u*k)%v=j%v := by
  let P := fun j => ∃ k,(i+u*k)%v=j%v
  apply cover (P:=P) hv cop.symm _ i ⟨0,by simp⟩ _ j
  · intro k;unfold P;rw [Nat.add_mod_right]
  rintro a ⟨k,h⟩
  refine ⟨k+1,?_⟩
  rw [Nat.mul_succ,←Nat.add_assoc,←Nat.mod_add_mod,h,Nat.mod_add_mod]

theorem Returns.residue (p : Returns A u) (h : i%u=j%u) : A i=A j := by
  have f : Period (fun i => (A i).val) u := fun i => congrArg Fin.val (p i)
  apply Fin.ext
  exact (periodic_mod f i).symm.trans (by rw [h];exact periodic_mod f j)

theorem independent (hv : 0<v) (cop : Nat.Coprime u v) (px : Period X u) (py : Period Y v)
    (ra : Returns A u) (rb : Returns B v) (g : ∀ i,Allowed (X i) (Y i) (A i) (B i))
    (i j : Nat) : Allowed (X i) (Y j) (A i) (B j) := by
  obtain ⟨k,h⟩ := align hv cop i j
  have y : Y (i+u*k)=Y j := by rw [←periodic_mod py (i+u*k),h,periodic_mod py]
  have a := g (i+u*k)
  rwa [Window.congruent px,y,ra.residue (Nat.add_mul_mod_self_left _ _ _),rb.residue h] at a

def Uses (X : Word) (A : Shade) := ∃ i,X i=0 ∧ (A i=1 ∨ A i=2)

theorem edge (dx : Digits 2 X) (t : Tone X A) (i : Nat) :
    (A i=2 ∧ A (i+1)≠2 ↔ X i=0 ∧ A i=2) ∧
    (A i≠2 ∧ A (i+1)=2 ↔ X i=0 ∧ A i=1) := by
  rw [t i]
  exact (show ∀ x : Fin 2,∀ a : Hue,
    (a=2 ∧ num x-a≠2 ↔ x.val=0 ∧ a=2) ∧
    (a≠2 ∧ num x-a=2 ↔ x.val=0 ∧ a=1) by decide) ⟨_,dx i⟩ (A i)

theorem directions (hu : 0<u) (dx : Digits 2 X) (t : Tone X A)
    (per : Returns A u) (h : Uses X A) :
    (∃ i,X i=0 ∧ A i=2) ∧ ∃ j,X j=0 ∧ A j=1 := by
  have both : (∃ i,A i=2) ∧ ∃ j,A j≠2 := by
    obtain ⟨i,e,f|f⟩ := h
    · have k := (edge dx t i).2.mpr ⟨e,f⟩
      exact ⟨⟨_,k.2⟩,⟨_,k.1⟩⟩
    exact ⟨⟨_,f⟩,⟨_,((edge dx t i).1.mpr ⟨e,f⟩).2⟩⟩
  obtain ⟨⟨i,e⟩,j,f⟩ := both
  let g : Word := fun k => if A k=2 then 0 else 1
  let z : Word := fun k => if A k=2 then 1 else 0
  have pg : Period g u := by intro k;unfold g;rw [per]
  have pz : Period z u := by intro k;unfold z;rw [per]
  have ng : ¬FlatWord g := fun r => by have a := (r i).trans (r j).symm;simp [g,e,f] at a
  have nz : ¬FlatWord z := fun r => by have a := (r i).trans (r j).symm;simp [z,e,f] at a
  obtain ⟨k,m,l⟩ := zero_exit hu pg ng ⟨i,by simp [g,e]⟩
  obtain ⟨w,s,r⟩ := zero_exit hu pz nz ⟨j,by simp [z,f]⟩
  exact ⟨⟨k,(edge dx t k).1.mp ⟨by simpa [g] using m,by simpa [g] using l⟩⟩,
    ⟨w,(edge dx t w).2.mp ⟨by simpa [z] using s,by simpa [z] using r⟩⟩⟩

theorem bottom (h : ¬Uses X A) (k : X i=0) : A i=0 := by
  have e : ¬(A i=1 ∨ A i=2) := fun r => h ⟨i,k,r⟩
  exact (show ∀ a : Hue,¬(a=1 ∨ a=2) → a=0 by decide) _ e

theorem zeros (dx : Digits 2 X) (n : ¬FlatWord X) : ∃ i,X i=0 := by
  apply Classical.byContradiction;intro w
  apply n;intro i
  have a : X i≠0 := fun e => w ⟨i,e⟩
  have b : X 0≠0 := fun e => w ⟨0,e⟩
  have := dx i;have := dx 0;omega

theorem ones (hu : 0<u) (px : Period X u) (dx : Digits 2 X)
    (nx : ¬FlatWord X) (t : Tone X A) (h : ¬Uses X A) :
    ∃ i,X i=1 ∧ A i=0 ∧ X (i+1)=1 ∧ A (i+1)=1 := by
  obtain ⟨i,e,f⟩ := zero_exit hu px nx (zeros dx nx)
  have a : A (i+1)=0 := by rw [t i,e,bottom h e];rfl
  have x : X (i+1)=1 := by have := dx (i+1);omega
  have b : A (i+1+1)=1 := by rw [t (i+1),x,a];rfl
  have ne : X (i+1+1)≠0 := fun e => (show (1 : Hue)≠0 by decide) (b.symm.trans (bottom h e))
  exact ⟨i+1,x,a,by have := dx (i+1+1);omega,b⟩

theorem clash (hu : 0<u) (hv : 0<v) (px : Period X u) (py : Period Y v)
    (dx : Digits 2 X) (dy : Digits 2 Y) (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (a : Tone X A) (b : Tone Y B) (ra : Returns A u) (rb : Returns B v)
    (g : ∀ i j,Allowed (X i) (Y j) (A i) (B j)) : False := by
  by_cases l : Uses X A
  · obtain ⟨⟨i,e,t⟩,j,f,s⟩ := directions hu dx a ra l
    by_cases r : Uses Y B
    · obtain ⟨k,h,v⟩ := (directions hv dy b rb r).2
      exact (g i k).1 ⟨e,h,by rw [t,v];rfl⟩
    obtain ⟨k,h⟩ := zeros dy ny
    exact (g j k).1 ⟨f,h,by rw [s,bottom r h];rfl⟩
  by_cases r : Uses Y B
  · obtain ⟨k,h,v⟩ := (directions hv dy b rb r).1
    obtain ⟨i,e⟩ := zeros dx nx
    exact (g i k).1 ⟨e,h,by rw [bottom l e,v];rfl⟩
  obtain ⟨i,e,t,_⟩ := ones hu px dx nx a l
  obtain ⟨j,_,_,f,s⟩ := ones hv py dy ny b r
  exact (g i (j+1)).2 ⟨e,f,by rw [s,t];rfl⟩

#print axioms clash
end Ribbon.Binary
